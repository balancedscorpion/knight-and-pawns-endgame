/* plan.hpp: the tables that Lean has to make, what they look up in each other, in which rounds they are made, and when each half of them can go.
   The lookups are those of Further/Tables.lean and Further/Duel.lean, the format of the list is that of Further/Read.lean. */
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std; typedef uint64_t u64;
inline u64 bit(int s) { return 1ull << s; } inline bool has(u64 a, int s) { return a >> s & 1; } inline int cnt(u64 a) { return __builtin_popcountll(a); } inline int pop(u64& a) { const int s = __builtin_ctzll(a); a &= a - 1; return s; }
/* 0 none, 1 knight, 2 bishop, 3 rook, 4 queen */
struct Key { int x, y, z; u64 V, O; bool operator==(const Key& k) const { return x == k.x && y == k.y && z == k.z && V == k.V && O == k.O; } bool operator<(const Key& k) const { return tie(V, O, x, y, z) < tie(k.V, k.O, k.x, k.y, k.z); } };
struct KH { size_t operator()(const Key& k) const { return (k.V * 0x9E3779B97F4A7C15ull ^ k.O * 0xD6E8FEB86659FD93ull) * (1 + k.x + 5 * k.y + 25 * k.z) >> 7; } };
inline int cov(int x) { return x == 2 || x == 3 ? 4 : x; }
inline bool bare(const Key& k) { return !k.x && !k.y && !k.V; }
/* every table that the rows of k may be compared with */
template <class F> void deps(const Key& k, F f) { const auto [x, y, z, V, O] = k; const u64 S = V | O; auto like = [&](auto g) { if (x == 4) g(4), g(3), g(2); else g(x); };
  auto go = [&](Key m) { if (!bare(m) && !(m == k)) f(m); };
  /* two knights against pawns, where Black waits: a new queen or knight of his at once (the rest is below) */
  if (y && !z) for (u64 a = O; a;) { const int p = pop(a); if (p >= 16) continue; const u64 R = O & ~bit(p); for (int q : {4, 1}) { go({x, y, q, V, R}); go({x, 0, q, V, R}); } }
  for (u64 a = O; a;) go({x, y, z, V, O & ~bit(pop(a))});
  for (u64 a = V; a;) go({x, y, z, V & ~bit(pop(a)), O});
  auto after = [&](int s, int t) { const u64 V1 = V & ~bit(s), R = O & ~bit(t); if (t < 56) { go({x, y, z, V1 | bit(t), R}); return; }
    if (y) return; if (!x) { if (z) go({4, 0, z, V1, R}), go({1, 0, z, V1, R}), go({0, 0, z, V1, R}); else for (int u = 1; u < 5; u++) go({u, 0, 0, V1, R}); return; }
    if (z) { go({x, 4, z, V1, R}); go({x, 1, z, V1, R}); go({x, 0, z, V1, R}); go({4, 0, z, V1, R}); go({1, 0, z, V1, R}); return; }
    for (int u = 1; u < 5; u++) { go({x, u, 0, V1, R}); go({u, 0, 0, V1, R}); for (u64 b = R; b;) { const int p = pop(b); for (int d : {-9, -7}) { const int v = p + d; if (abs(p % 8 - (v & 7)) != 1 || v < 0) continue; if (v < 8) for (int q : {4, 1}) go({cov(u), 0, q, V1, R & ~bit(p)}); else go({u, 0, 0, V1, (R & ~bit(p)) | bit(v)}); } if (p < 16) for (int q : {4, 1}) go({cov(x), cov(u), q, V1, R & ~bit(p)}); } } go({x, 0, 0, V1, R}); };
  for (u64 a = V; a;) { const int s = pop(a); if (!has(S, s + 8)) { after(s, s + 8); if (s < 16 && !has(S, s + 16)) { after(s, s + 16); if (!z) for (int d : {-1, 1}) { const int p = s + 16 + d; if (p / 8 == (s + 16) / 8 && has(O, p)) go({x, y, z, V & ~bit(s), (O & ~bit(p)) | bit(s + 8)}); } } }
    for (int d : {7, 9}) { const int t = s + d; if (t < 64 && abs(t % 8 - s % 8) == 1) { if (has(O, t)) after(s, t); else if (z && !y && !has(V, t)) { if (t < 56) like([&](int u) { go({u, 0, 0, (V & ~bit(s)) | bit(t), O}); }); else if (!x) for (int u = 1; u < 5; u++) go({u, 0, 0, V & ~bit(s), O}); } } } }
  if (x) go({y, 0, z, V, O}); if (y) go({x, 0, z, V, O});
  auto left = [&](u64 V1, u64 O1) { go({x, y, z, V1, O1}); }; auto took = [&](u64 O1) { if (x) go({y, 0, z, V, O1}); if (y) go({x, 0, z, V, O1}); };
  for (u64 a = O; a;) { const int s = pop(a), t = s - 8; const u64 R = O & ~bit(s); if (s < 8) { /* the queen who stays becomes the one who moves, if White has taken that one */ if (z) go({x, y, 4, V, R}); continue; } if (!has(S, t)) { if (z && t < 8) left(V, R | bit(t)); else if (t >= 8) { left(V, R | bit(t)); if (s >= 48 && !has(S, t - 8)) left(V, R | bit(t - 8)); } else if (!z && !y) for (int q : {4, 1}) go({cov(x), 0, q, V, R}); }
    for (int d : {-9, -7}) { const int v = s + d; if (v < 0 || abs(s % 8 - v % 8) != 1 || has(O, v)) continue; if (z && v < 8) took(R | bit(v)); else if (v < 8) { if (!z && !y) for (int q : {4, 1}) go({0, 0, q, V, R}); } else if (has(V, v)) left(V & ~bit(v), R | bit(v)); else took(R | bit(v)); } }
  if (z && !y) like([&](int u) { go({u, 0, 0, V, O}); }); }

/* Which half of j does i look at? false: b, Black is to move (so White has just moved), true: w */
inline bool half(const Key& i, const Key& j) {
  if (!i.z && j.z) return true; /* Black has a new man */
  const int men = (j.x != 0) + (j.y != 0) - (i.x != 0) - (i.y != 0);
  if (men > 0) return false; /* White has one */
  if (i.z && !j.z) return false; /* White has taken Black's man */
  if (men < 0) return true; /* Black has taken one of White's */
  if (cnt(j.V) < cnt(i.V)) return true;
  if (j.V != i.V) return false;
  return cnt(j.O) == cnt(i.O); }
struct Table { Key k; u64 ks; bool duo() const { return k.y && k.z; } bool wait() const { return k.y && !k.z; }
  /* MB for one half; processor seconds in Lean */
  double mb() const { return duo() ? 134.2 : wait() ? 2.1 : (k.z && k.x ? 64.0 : 1.0) * cnt(ks) * 64 * 8 / 1e6; }
  double work() const { return duo() ? 32 : wait() ? 0.55 : k.z && k.x ? 0.003 * cnt(ks) + 0.01 : 0.01; } };
const double SMALL = 16.8; /* MB: what is kept of a half for new men */
struct Use { int to; bool w, whole; };
struct Tables { vector<Table> T; unordered_map<Key, int, KH> at; vector<vector<Use>> D; int start = -1, side = 1; /* what has to be there at the end: this table, with White to move (1) or Black (0) */
  void add(const Key& k, u64 ks) { if (bare(k)) return; auto z = at.find(k); if (z != at.end()) { T[z->second].ks |= ks; return; } at[k] = T.size(); T.push_back({k, ks}); }
  void link() { const int n = T.size(); D.assign(n, {}); for (int i = 0; i < n; i++) { set<int> seen; deps(T[i].k, [&](const Key& m) { const auto z = at.find(m); if (z != at.end() && seen.insert(z->second).second) D[i].push_back({z->second, half(T[i].k, m), T[i].duo() && m.y && m.z}); }); } } };
/* One table that is made in one round. The same one can be made again later. Up to which round each half is needed, and up to which one as a whole */
struct Item { int t, round; int last[2] = {0, 0}, whole[2] = {0, 0}; };
struct List { const Tables& S; vector<Item> I; int rounds = 0; List(const Tables& S) : S(S) {}
  void lives() { vector<vector<int>> of(S.T.size()); rounds = 0; for (size_t i = 0; i < I.size(); i++) of[I[i].t].push_back(i), rounds = max(rounds, I[i].round + 1); for (auto& v : of) sort(v.begin(), v.end(), [&](int a, int b) { return I[a].round < I[b].round; });
    for (auto& x : I) for (int h : {0, 1}) x.last[h] = x.whole[h] = x.round;
    for (auto& x : I) for (auto& u : S.D[x.t]) { int best = -1; for (int j : of[u.to]) if (I[j].round < x.round) best = j; if (best < 0) { fprintf(stderr, "a table comes too late\n"); exit(1); } auto& y = I[best]; y.last[u.w] = max(y.last[u.w], x.round); if (u.whole) y.whole[u.w] = max(y.whole[u.w], x.round); }
    for (auto& v : of) for (size_t z = 1; z < v.size(); z++) if (max(I[v[z - 1]].last[0], I[v[z - 1]].last[1]) >= I[v[z]].round) { fprintf(stderr, "a table is made again too early\n"); exit(1); }
    if (getenv("KEEP")) for (auto& x : I) for (int h : {0, 1}) x.last[h] = x.whole[h] = rounds; /* for tests: nothing is thrown away, and every table in Lean has to be the same as without this */
    if (S.start >= 0 && !of[S.start].empty()) I[of[S.start].back()].last[S.side] = rounds; }
  /* the most memory at the end of a round, before anything is thrown away; where, and the time with so many cores */
  double peak(int* where = nullptr) const { vector<double> d(rounds + 2, 0); for (auto& x : I) for (int h : {0, 1}) { const Table& t = S.T[x.t]; if (t.duo()) d[x.round] += t.mb(), d[x.whole[h] + 1] -= t.mb() - SMALL, d[max(x.last[h], x.whole[h]) + 1] -= SMALL; else d[x.round] += t.mb(), d[min(x.last[h], rounds) + 1] -= t.mb(); } double a = 0, m = 0; for (int r = 0; r < rounds; r++) { a += d[r]; if (a > m) { m = a; if (where) *where = r; } } return m; }
  double time(int cores) const { vector<double> s(rounds, 0), a(rounds, 0); for (auto& x : I) { const Table& t = S.T[x.t]; const double w = t.work(); s[x.round] += w; a[x.round] = max(a[x.round], t.duo() ? w / min(cores, 8) : w); } double r = 0; for (int i = 0; i < rounds; i++) r += max(s[i] / cores, a[i]); return r; }
  string text() const { string out; auto num = [&](int v) { if (v > 255) { fprintf(stderr, "too big\n"); exit(1); } for (; v >= 91; v -= 91) out += '~'; out += char(35 + v); }; auto set = [&](u64 a) { num(cnt(a)); while (a) num(pop(a)); }; auto time = [&](int v) { if (v < 0) num(255); else if (v < 200) num(v); else { if (v >= 11200) { fprintf(stderr, "a table stays too long\n"); exit(1); } num(199 + v / 200); num(v % 200); } };
    vector<vector<int>> L(rounds); for (size_t i = 0; i < I.size(); i++) L[I[i].round].push_back(i); for (auto& l : L) { sort(l.begin(), l.end(), [&](int a, int b) { return S.T[I[a].t].k < S.T[I[b].t].k; });
      for (int i : l) { const Item& x = I[i]; const Table& t = S.T[x.t]; num(t.k.x); num(t.k.y); num(t.k.z); set(t.k.V); set(t.k.O); for (int h : {0, 1}) time(x.last[h] >= rounds ? -1 : max(x.last[h], x.whole[h]) - x.round); if (t.duo()) for (int h : {0, 1}) time(x.whole[h] - x.round); else if (!t.wait()) { if (cnt(t.ks) > 33) { num(100 + cnt(~t.ks)); for (u64 b = ~t.ks; b;) num(pop(b)); } else set(t.ks); } } num(200); } return out; }
  void save(const char* file, const string& name) const { const string s = text(); FILE* f = fopen(file, "w"); if (!f) { fprintf(stderr, "can't write %s\n", file); exit(1); } fwrite(s.data(), 1, s.size(), f); fclose(f); double w = 0; for (auto& x : I) w += S.T[x.t].work(); int r = 0; const double m = peak(&r); printf("%s: %zu tables, %zu of them again, %d rounds, at most %.0f MB at a time (round %d), about %.0f s with 8 cores (%.0f with one), %zu bytes\n", name.c_str(), I.size(), I.size() - S.T.size(), rounds, m, r, time(8), w, s.size()); } };
inline string slurp(const char* f) { string s; FILE* h = fopen(f, "r"); if (!h) { fprintf(stderr, "no file %s\n", f); exit(1); } char b[1 << 16]; size_t n; while ((n = fread(b, 1, sizeof b, h))) s.append(b, n); fclose(h); return s; }
