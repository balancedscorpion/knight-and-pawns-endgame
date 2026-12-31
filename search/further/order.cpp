/* order <file from pick> <list> <white> <black>: in which order does Lean make the tables of Black's half? With little memory in use at any time.
   The tables are put into groups by the files of their pawns. A search looks for a good order of the groups, where the big tables of a group may be made more than once;
   then the tables are shared out to rounds. The search is the same every time with the same settings:
   TRIES=<n>   millions of tries for each thread (default 2),  THREADS=<n> (6),  FINE=<0..7> how fine the groups are (1),
   LAMBDA=<x>  MB that a second of extra work has to save (0.25),  ROUND=<s> seconds of work in one round (30),  AHEAD=<MB> how far a round may look ahead (800),
   DUOS=<n>    big tables in one round (4),  ORDER=<file> the order of the groups: it's written there, or read if it's there already */
#include "plan.hpp"
#include <array>
#include <atomic>
#include <cmath>
#include <queue>
#include <random>
#include <thread>
static double env(const char* n, double d) { return getenv(n) ? atof(getenv(n)) : d; }
static Tables S;
/* the groups */
static string files(u64 x) { string a; while (x) a += 'a' + pop(x) % 8; sort(a.begin(), a.end()); return a; }
static string kind(const Key& k) { return k.y && k.z ? "D" : k.y ? "W" : k.x && k.z ? "B" : k.z ? "l" : k.x ? "a" : "p"; }
static string group(const Key& k, int fine) { const u64 o = k.O & ~0xFFull; const string t = kind(k); string s;
  if ((fine & 4) && t != "D" && t != "l" && t != "p") s += string(k.V >> 48 & 255 ? "7" : "-") + (o >> 8 & 255 ? "2" : "-") + " "; /* just before a promotion */
  if (o && (t == "D" || t == "B" || t == "W")) { u64 z = o; const int p = pop(z); if (cnt(o) == 1) { if (fine & 1) s += string(1, char('1' + p / 8)) + " "; } else if (cnt(o) == 2 && (fine & 2)) { const int q = pop(z); s += string(1, char('1' + (p % 8 < q % 8 ? p : q) / 8)) + " "; } }
  return s + files(k.V) + "|" + files(o) + (k.O & 0xFF ? string("+") + char('A' + __builtin_ctzll(k.O & 0xFF)) : "") + " " + t; }
/* what a group leaves behind for other groups, and what it needs while it's being made */
struct Part { int c; vector<int> users; double mb; };
struct Groups { int m = 0; vector<string> name; vector<int> of; vector<vector<int>> in, need, user; vector<Part> parts; vector<double> inner, work; vector<char> again;
  void make(int fine) { const int n = S.T.size(); of.assign(n, 0); map<string, int> ci; for (int i = 0; i < n; i++) { const string c = group(S.T[i].k, fine); if (!ci.count(c)) { const int z = ci.size(); ci[c] = z; name.push_back(c); } of[i] = ci[c]; } m = name.size(); link();
    /* groups that need each other in a circle become one */
    vector<int> num(m, -1), low(m, 0), comp(m, -1), st; int t = 0, k = 0; function<void(int)> go = [&](int c) { num[c] = low[c] = t++; st.push_back(c); for (int d : need[c]) { if (num[d] < 0) go(d), low[c] = min(low[c], low[d]); else if (comp[d] < 0) low[c] = min(low[c], num[d]); } if (low[c] == num[c]) { for (;;) { const int d = st.back(); st.pop_back(); comp[d] = k; if (d == c) break; } k++; } }; for (int c = 0; c < m; c++) if (num[c] < 0) go(c);
    if (k < m) { printf("%d groups that need each other become fewer: %d\n", m, k); vector<string> nm(k); for (int c = 0; c < m; c++) nm[comp[c]] = name[c]; name = nm; for (int& c : of) c = comp[c]; m = k; link(); }
    inside(); }
  void link() { vector<set<int>> x(m); for (size_t i = 0; i < of.size(); i++) for (auto& u : S.D[i]) if (of[u.to] != of[i]) x[of[i]].insert(of[u.to]); need.assign(m, {}); user.assign(m, {}); for (int c = 0; c < m; c++) for (int d : x[c]) need[c].push_back(d), user[d].push_back(c); }
  void inside() { const int n = S.T.size(); in.assign(m, {}); vector<vector<int>> U(n); vector<int> left(n, 0); for (int i = 0; i < n; i++) for (auto& u : S.D[i]) if (of[u.to] == of[i]) left[i]++, U[u.to].push_back(i);
    auto rank = [&](int i) { const Key& k = S.T[i].k; int up = 0, down = 0; for (u64 a = k.O; a;) up += pop(a) / 8; for (u64 a = k.V; a;) down += 7 - pop(a) / 8; return make_tuple(S.T[i].duo() ? 1 : 0, up, down, k.V, k.O, k.y, i); }; typedef decltype(rank(0)) R; vector<priority_queue<R, vector<R>, greater<R>>> q(m); for (int i = 0; i < n; i++) if (!left[i]) q[of[i]].push(rank(i));
    size_t all = 0; for (int c = 0; c < m; c++) { while (!q[c].empty()) { const int i = get<6>(q[c].top()); q[c].pop(); in[c].push_back(i); for (int j : U[i]) if (--left[j] == 0) q[c].push(rank(j)); } all += in[c].size(); } if (all != (size_t)n) { printf("tables that need each other in a circle\n"); exit(1); }
    work.assign(m, 0); again.assign(m, 1); for (int i = 0; i < n; i++) work[of[i]] += S.T[i].work(), again[of[i]] &= S.T[i].duo();
    vector<int> at(n); for (auto& l : in) for (size_t z = 0; z < l.size(); z++) at[l[z]] = z; vector<vector<pair<int, int>>> V(n); /* user, which half and whether whole */ for (int i = 0; i < n; i++) for (auto& u : S.D[i]) V[u.to].push_back({i, u.w + 2 * u.whole});
    map<pair<int, vector<int>>, double> g; inner.assign(m, 0); for (int c = 0; c < m; c++) { const int e = in[c].size() - 1; vector<double> d(e + 3, 0); for (int i : in[c]) { set<int> out[4]; int l[4] = {at[i], at[i], at[i], at[i]}; for (auto& v : V[i]) { const int x = of[v.first]; if (x != c) out[v.second].insert(x), l[v.second] = e; else l[v.second] = max(l[v.second], at[v.first]); } if (i == S.start) l[S.side] = e;
          auto put = [&](const set<int>& o, int last, double mb) { d[at[i]] += mb, d[last + 1] -= mb; if (!o.empty()) g[{c, vector<int>(o.begin(), o.end())}] += mb; }; for (int h : {0, 1}) { if (S.T[i].duo()) { put(out[h + 2], l[h + 2], S.T[i].mb() - SMALL); set<int> o = out[h]; o.insert(out[h + 2].begin(), out[h + 2].end()); put(o, max(l[h], l[h + 2]), SMALL); } else put(out[h], l[h], S.T[i].mb()); } }
      double a = 0; for (double x : d) a += x, inner[c] = max(inner[c], a); } for (auto& x : g) parts.push_back({x.first.first, x.first.second, x.second}); } };
/* how good is an order of the groups? Some of them can come more than once: who needs one takes the last one before */
struct Score { const Groups& G; const double lambda = env("LAMBDA", 0.25); vector<array<int, 6>> p; vector<int> c; vector<double> M; double top = 0, extra = 0; Score(const Groups& G) : G(G), p(G.m), c(G.m), M(4 * G.m + 8) {}
  double operator()(const vector<int>& o) { const int n = o.size(); fill(c.begin(), c.end(), 0); extra = 0; for (int i = 0; i < n; i++) { const int x = o[i]; if (c[x] == 6) return 1e18; if (c[x]) extra += G.work[x]; p[x][c[x]++] = i; } fill(M.begin(), M.begin() + n + 2, 0); int e[6];
    for (auto& x : G.parts) { const int k = c[x.c]; const auto& q = p[x.c]; if (k == 1) { int l = q[0]; for (int u : x.users) { if (p[u][0] < q[0]) return 1e18; l = max(l, p[u][c[u] - 1]); } M[q[0] + 1] += x.mb; M[l + 1] -= x.mb; } else { for (int z = 0; z < k; z++) e[z] = q[z]; for (int u : x.users) for (int y = 0; y < c[u]; y++) { const int pu = p[u][y]; int z = k - 1; while (z >= 0 && q[z] > pu) z--; if (z < 0) return 1e18; e[z] = max(e[z], pu); } for (int z = 0; z < k; z++) M[q[z] + 1] += x.mb, M[e[z] + 1] -= x.mb; } }
    double a = 0, t = 0, sum = 0; for (int i = 0; i < n; i++) { a += M[i]; const double y0 = a + G.inner[o[i]]; t = max(t, y0); const double y = y0 / 1e4; sum += y * y * y * y * y * y; } top = t; return pow(sum, 1.0 / 6) * 1e4 * 0.3 + t * 0.7 + lambda * extra; } };
static vector<int> search(const Groups& G) { const int m = G.m, threads = env("THREADS", 6); const long tries = env("TRIES", 2) * 1e6; vector<int> dups; for (int c = 0; c < m; c++) if (G.again[c]) dups.push_back(c);
  vector<double> best(threads, 1e18), top(threads), extra(threads); vector<vector<int>> bo(threads); vector<thread> ts;
  for (int t = 0; t < threads; t++) ts.emplace_back([&, t] { mt19937 r(t + 1); Score score(G); vector<int> o, q; { vector<char> done(m, 0); function<void(int)> go = [&](int c) { if (done[c]) return; done[c] = 1; auto k = G.need[c]; for (size_t i = k.size(); i > 1; i--) swap(k[i - 1], k[r() % i]); for (int d : k) go(d); o.push_back(c); }; go(G.of[S.start]); for (int c = 0; c < m; c++) go(c); }
    double now = score(o), T = 1500; best[t] = now, bo[t] = o, top[t] = score.top; vector<char> want(m); for (long z = 0; z < tries; z++) { if (z % 256 == 0) T = 1500 * pow(0.005, double(z) / tries);
      const int N = o.size(), i = r() % N, c = o[i], w = r() % 16;
      if (w < 7) { /* a group goes somewhere else */ const int R = r() % 2 ? N : 30, j = max(0, min(N - 1, i + (int)(r() % (2 * R + 1)) - R)); if (i == j) continue; q = o; q.erase(q.begin() + i); q.insert(q.begin() + j, c); }
      else if (w < 10) { /* earlier, with everything it needs */ const int to = max(0, i - 1 - (int)(r() % 60)); fill(want.begin(), want.end(), 0); want[c] = 1; for (int y = i; y >= to; y--) if (want[o[y]]) for (int d : G.need[o[y]]) want[d] = 1; q.assign(o.begin(), o.begin() + to); for (int y = to; y <= i; y++) if (want[o[y]]) q.push_back(o[y]); for (int y = to; y <= i; y++) if (!want[o[y]]) q.push_back(o[y]); q.insert(q.end(), o.begin() + i + 1, o.end()); }
      else if (w < 13) { /* later, with everything that needs it */ const int till = min(N - 1, i + 1 + (int)(r() % 60)); fill(want.begin(), want.end(), 0); want[c] = 1; for (int y = i; y <= till; y++) if (want[o[y]]) for (int d : G.user[o[y]]) want[d] = 1; q.assign(o.begin(), o.begin() + i); for (int y = i; y <= till; y++) if (!want[o[y]]) q.push_back(o[y]); for (int y = i; y <= till; y++) if (want[o[y]]) q.push_back(o[y]); q.insert(q.end(), o.begin() + till + 1, o.end()); }
      else if (w < 15) { /* once more */ if (dups.empty()) continue; const int j = r() % (N + 1), d = r() % 4 && j < N && !G.need[o[j]].empty() ? G.need[o[j]][r() % G.need[o[j]].size()] : dups[r() % dups.size()]; if (!G.again[d] || N + 1 >= 4 * m) continue; q = o; q.insert(q.begin() + j, d); }
      else { /* once less */ if (count(o.begin(), o.end(), c) < 2) continue; q = o; q.erase(q.begin() + i); }
      const double e = score(q); if (e <= now || (e < 1e17 && exp((now - e) / T) > (r() % 1000000) / 1e6)) { o.swap(q), now = e; if (e < best[t]) best[t] = e, bo[t] = o, top[t] = score.top, extra[t] = score.extra; } } });
  for (auto& t : ts) t.join(); int b = 0; printf("  "); for (int t = 0; t < threads; t++) { printf(" %.0f MB (+%.0f s)", top[t], extra[t]); if (best[t] < best[b]) b = t; } puts(""); return bo[b]; }
/* the tables of an order in rounds: as many at once as make sense, but not far ahead of the order */
static void rounds(const Groups& G, const vector<int>& o, List& L) { struct One { int t, left = 0, ready = 0; vector<int> out; }; vector<One> I; vector<int> now(S.T.size(), -1); vector<vector<int>> users; /* of the latest copy */ auto edge = [&](int a, int b) { I[a].out.push_back(b), I[b].left++; }; vector<vector<int>> of(S.T.size());
  for (int c : o) for (int t : G.in[c]) { const int i = I.size(); I.push_back({t}); if (now[t] >= 0) { edge(now[t], i); for (int u : of[t]) edge(u, i); of[t].clear(); } for (auto& u : S.D[t]) edge(now[u.to], i), of[u.to].push_back(i); now[t] = i; }
  const double W = env("ROUND", 30), ahead = env("AHEAD", 800); const int n = I.size(); vector<char> done(n, 0); int first = 0, r = 0, left = n; while (left) { while (done[first]) first++; double work = 0, mb = 0; int duos = 0; vector<int> now; for (int i = first; i < n && work < W && mb < ahead; i++) { if (done[i]) continue; const Table& t = S.T[I[i].t]; const bool can = !I[i].left && !(t.duo() && duos >= (int)env("DUOS", 4)); if (can) now.push_back(i), work += t.duo() ? W / 4 : t.work(), duos += t.duo(); if (i > first && !t.duo()) mb += 2 * t.mb(); else if (i > first) mb += 2 * SMALL; }
    for (int i : now) done[i] = 1, left--, L.I.push_back({I[i].t, r}); for (int i : now) for (int j : I[i].out) I[j].left--; r++; } }
int main(int argc, char** argv) { if (argc < 5) { printf("order <file from pick> <list> <white> <black>, for example: order ce-adh.raw ce-adh.txt ce adh\n"); return 1; } setvbuf(stdout, 0, _IOLBF, 0);
  const string s = slurp(argv[1]); for (size_t i = 0; i < s.size();) { const size_t e = s.find('\n', i); const string l = s.substr(i, e - i); i = e + 1; Key k{0, 0, 0, 0, 0}; unsigned long long V, O, w; int a, b, c, d, f;
    if (l[0] == 'T') { sscanf(l.c_str(), "T %d %d %llu %llu %llu", &k.x, &k.z, &V, &O, &w); k.V = V, k.O = O; S.add(k, w); }
    else if (l[0] == 'F') { sscanf(l.c_str(), "F %llu %llu", &V, &O); k.x = k.y = 1, k.V = V, k.O = O; S.add(k, 0); }
    else if (l[0] == 'D') { sscanf(l.c_str(), "D %d %d %llu %llu %d %d %d %d %d %llu", &k.y, &k.z, &V, &O, &a, &b, &c, &d, &f, &w); k.x = 1, k.y = cov(k.y), k.V = V, k.O = O; if (k.z != 4 || !k.y) { printf("not a table that can be made: %s\n", l.c_str()); return 1; } S.add(k, 0); } }
  u64 V = 0, O = 0; for (const char* c = argv[3]; *c; c++) V |= bit(8 + *c - 'a'); for (const char* c = argv[4]; *c; c++) O |= bit(48 + *c - 'a'); const auto z = S.at.find(Key{1, 0, 0, V, O}); if (z == S.at.end()) { printf("the start isn't there\n"); return 1; } S.start = z->second; S.link();
  Groups G; G.make(env("FINE", 1)); printf("%zu tables in %d groups\n", S.T.size(), G.m); vector<int> o; const char* keep = getenv("ORDER"); if (keep) if (FILE* f = fopen(keep, "r")) { int c; while (fscanf(f, "%d", &c) == 1) o.push_back(c); fclose(f); }
  if (o.empty()) { o = search(G); if (keep) { FILE* f = fopen(keep, "w"); for (int c : o) fprintf(f, "%d\n", c); fclose(f); } } List L(S); rounds(G, o, L); L.lives(); L.save(argv[2], string(argv[3]) + " " + argv[4]); }
