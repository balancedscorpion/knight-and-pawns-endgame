/* knights.hpp: White has a king, maybe a knight, and a queen or one pawn on c5, c6 or c7; Black has a king and a knight. Exact: in how many rounds does White take a man
   or move his pawn (or give mate) so that he still wins? One word per place of the others, with the squares of Black's knight. */
#pragma once
#include <thread>
#include <atomic>
#include <vector>
namespace kn {
static u64 BE[64][64]; static bool LINE[64][64];
static void par(int threads, size_t n, const function<void(size_t)>& f) { atomic<size_t> next{0}; auto work = [&] { for (size_t i; (i = next++) < n;) f(i); }; vector<thread> t; for (int i = 1; i < threads; i++) t.emplace_back(work); work(); for (auto& x : t) x.join(); }
static void lines() { const int D[8][2] = {{0, 1}, {1, 0}, {1, 1}, {-1, 1}, {0, -1}, {-1, 0}, {-1, -1}, {1, -1}}; for (int s = 0; s < 64; s++) for (auto& d : D) { u64 a = 0; for (int f = s % 8 + d[0], r = s / 8 + d[1]; f >= 0 && f < 8 && r >= 0 && r < 8; f += d[0], r += d[1]) { LINE[s][8 * r + f] = true; BE[s][8 * r + f] = a; a |= bit(8 * r + f); } } }
static u64 seeQ(u64 occ, int s) { u64 a = 0; for (u64 b = LINES[s]; b;) { const int t = pop(b); if (!(BE[s][t] & occ)) a |= bit(t); } return a; }
static u64 hopN(u64 a) { u64 h = 0; while (a) h |= NA[pop(a)]; return h; }
/* ---- Black has only his king ---- m: the queen (kind 0) or the pawn's square (kind 1); n: 64 if there is no knight */
static vector<char> QB; /* Black to move, queen and maybe a knight: 65 * 64^3 */ static inline size_t q4(int K, int k, int n, int m) { return ((((size_t)n << 6 | K) << 6 | k) << 6) | m; }
static bool queenWins(int K, int k, int n, int m) { /* Black to move */ const u64 occ = bit(K) | (n < 64 ? bit(n) : 0), at = seeQ(occ, m) | KA[K] | (n < 64 ? NA[n] : 0); u64 at2 = at; for (u64 a = LINES[m]; a;) { const int t = pop(a); if (!(BE[m][t] & occ)) at2 |= bit(t); } bool any = false; for (u64 a = KA[k] & ~bit(K); a;) { const int t = pop(a); if (t == m) { if (!has(KA[K] | (n < 64 ? NA[n] : 0), t)) return false; continue; } if (has(at2 & ~(t == n ? 0 : 0), t)) continue; any = true; } return any || has(at, k); }
/* pawns b, c, d on the ranks 5 to 7 */
struct BareP { vector<char> w, b; }; static BareP BP_[64]; static inline size_t p3(int K, int k, int n) { return ((size_t)n << 6 | K) << 6 | k; }
static void bare(int p, int threads) { BareP& T = BP_[p]; T.w.assign(65 * 4096, 0); T.b.assign(65 * 4096, 0); atomic<bool> again{true}; while (again) { again = false;
    par(threads, 65, [&](size_t n_) { const int n = n_; for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { if (K == k || K == p || k == p || n == p || n == K || n == k || has(KA[K], k)) continue; const size_t i = p3(K, k, n); const u64 kn = n < 64 ? bit(n) : 0; const bool check = has(WPA[p], k) || (kn && has(NA[n], k));
        if (!T.w[i] && !check) { bool win = false; for (u64 a = KA[K] & ~KA[k] & ~bit(p) & ~kn; a && !win;) win = T.b[p3(pop(a), k, n)]; if (kn) for (u64 a = NA[n] & ~bit(K) & ~bit(k) & ~bit(p); a && !win;) win = T.b[p3(K, k, pop(a))]; const int t = p + 8; if (!win && t != K && t != k && t != n) win = t >= 56 ? queenWins(K, k, n, t) : (bool)BP_[t].b[i]; if (win) T.w[i] = 1, again = true; }
        if (!T.b[i]) { bool all = true, any = false; for (u64 a = KA[k] & ~KA[K]; a && all;) { const int t = pop(a); if (t == p) { if (!(kn && has(NA[n], t))) all = false; continue; } if (has(WPA[p], t) || (kn && t != n && has(NA[n], t))) continue; any = true; all = T.w[p3(K, t, t == n ? 64 : n)]; } if (all && (any || check)) T.b[i] = 1, again = true; } } }); } }
/* Black to move, he has only his king */
static bool winsBare(int K, int k, int n, int kind, int m) { return kind == 0 ? QB[q4(K, k, n, m)] : BP_[m].b[p3(K, k, n)]; }
/* ---- Black has a knight ---- */
static const int PSQ[4] = {-1, 50, 42, 34};
struct Tab { int kind; bool N; vector<u64> w, b; vector<uint8_t> need; size_t size() const { return (size_t)4096 * (N ? 64 : 1) * (kind ? 1 : 64); } size_t at(int K, int k, int n, int m) const { size_t i = K << 6 | k; if (N) i = i << 6 | n; if (!kind) i = i << 6 | m; return i; } };
static Tab TB[4][2];
static void solve(int kind, bool N, int threads) { Tab& T = TB[kind][N]; T.kind = kind; T.N = N; T.w.assign(T.size(), 0); T.b.assign(T.size(), 0); T.need.assign(T.size() * 64, 255); const Tab* L = N ? &TB[kind][0] : nullptr; const Tab* U = kind ? &TB[kind - 1][N] : nullptr; const size_t rest = T.size() / 4096;
  auto each = [&](const function<void(int, int, int, int, size_t)>& f) { par(threads, 4096, [&](size_t kk) { const int K = kk >> 6, k = kk & 63; if (K == k || has(KA[K], k)) return; for (size_t r = 0; r < rest; r++) { int n = 64, m = kind ? PSQ[kind] : (int)(r & 63); if (N) n = kind ? r : r >> 6; if (m == K || m == k || n == K || n == k || n == m) continue; f(K, k, n, m, kk * rest + r); } }); };
  /* the squares of the knight where Black isn't in check */ auto quiet = [&](int K, int k, int n, int m) -> u64 { if (n < 64 && has(NA[n], k)) return 0; if (kind) return has(WPA[m], k) ? 0 : ~0ull; if (!LINE[m][k] || BE[m][k] & (bit(K) | (n < 64 ? bit(n) : 0))) return ~0ull; return BE[m][k]; };
  each([&](int K, int k, int n, int m, size_t i) { const u64 occ = bit(K) | bit(k) | bit(m) | (n < 64 ? bit(n) : 0); u64 f = 0;
    for (u64 a = KA[K] & ~KA[k] & ~occ; a;) { const int t = pop(a); if (winsBare(t, k, n, kind, m)) f |= bit(t); } if (n < 64) for (u64 a = NA[n] & ~occ; a;) { const int t = pop(a); if (winsBare(K, k, t, kind, m)) f |= bit(t); }
    if (!kind) { for (u64 a = seeQ(occ, m) & ~occ; a;) { const int t = pop(a); if (winsBare(K, k, n, 0, t)) f |= bit(t); } } else { for (u64 a = WPA[m] & ~occ; a;) { const int t = pop(a); if (t >= 56 ? winsBare(K, k, n, 0, t) : winsBare(K, k, n, 1, t)) f |= bit(t); } const int t = m + 8; if (!has(occ, t)) f |= U->b[U->at(K, k, n, t)] & ~bit(t); }
    f &= quiet(K, k, n, m) & ~occ; T.w[i] = f; for (u64 a = f; a;) T.need[i * 64 + pop(a)] = 0; });
  for (int r = 0; r < 60; r++) { atomic<long> more{0};
    each([&](int K, int k, int n, int m, size_t i) { const u64 occ = bit(K) | bit(k) | bit(m) | (n < 64 ? bit(n) : 0), ok = ~occ & ~NA[K]; if (T.b[i] == ok) return; const u64 q = quiet(K, k, n, m); u64 l = ~0ull; if (n < 64 && has(NA[n], k)) l &= bit(n); if (kind) { if (has(WPA[m], k)) l &= bit(m); } else if (LINE[m][k] && !(BE[m][k] & (bit(K) | (n < 64 ? bit(n) : 0)))) l &= BE[m][k] | bit(m);
      u64 e = l & ~occ & ~T.w[i], any = l & ~occ; if (n < 64 && has(l, n)) { any |= bit(n); if (!has(L->w[L->at(K, k, 0, m)], n)) e |= bit(n); } if (has(l, m)) any |= bit(m), e |= bit(m); u64 esc = hopN(e), can = hopN(any);
      for (u64 a = KA[k] & ~KA[K] & ~bit(K); a;) { const int t = pop(a); if (n < 64 && has(NA[n], t)) continue; if (kind && t != m && has(WPA[m], t)) continue; u64 lx = ~bit(t); if (!kind && t != m && LINE[m][t] && !(BE[m][t] & (bit(K) | (n < 64 && t != n ? bit(n) : 0)))) lx = BE[m][t] & ~bit(k); can |= lx; esc |= lx & (t == m ? ~0ull : t == n ? ~L->w[L->at(K, t, 0, m)] : ~T.w[T.at(K, t, n, m)]); }
      T.b[i] = ~esc & (can | ~q) & ok; });
    each([&](int K, int k, int n, int m, size_t i) { const u64 occ = bit(K) | bit(k) | bit(m) | (n < 64 ? bit(n) : 0), ok = ~occ & quiet(K, k, n, m), was = T.w[i]; if (was == ok) return; u64 f = 0; for (u64 a = KA[K] & ~KA[k] & ~occ; a;) { const int t = pop(a); f |= T.b[T.at(t, k, n, m)] & ~bit(t); } if (n < 64) for (u64 a = NA[n] & ~occ; a;) { const int t = pop(a); f |= T.b[T.at(K, k, t, m)] & ~bit(t); } if (!kind) for (u64 a = seeQ(occ, m) & ~occ; a;) { const int t = pop(a); f |= T.b[T.at(K, k, n, t)] & ~bit(t) & ~BE[m][t]; }
      f &= ok & ~was; if (!f) return; more += cnt(f); T.w[i] |= f; while (f) T.need[i * 64 + pop(f)] = r + 1; });
    if (getenv("SAY")) fprintf(stderr, "  kind %d%s round %d: %ld more\n", kind, N ? " with a knight" : "", r + 1, more.load()); if (!more) break; } }
static bool ready = false;
static void build(int threads) { if (ready) return; lines(); QB.assign((size_t)65 << 18, 0); par(threads, 65, [&](size_t n) { for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int m = 0; m < 64; m++) if (K != k && K != m && k != m && (int)n != K && (int)n != k && (int)n != m && !has(KA[K], k)) QB[q4(K, k, n, m)] = queenWins(K, k, n, m); }); for (int r = 6; r >= 4; r--) for (int f = 0; f < 5; f++) bare(8 * r + f, threads); for (int kind = 0; kind < 4; kind++) for (int N = 0; N < 2; N++) solve(kind, N, threads); ready = true; }
/* White to move. -1: he doesn't win, or it isn't one of these endings */
static int need(int K, int k, int N, int Q, u64 W, u64 B, int x) { if (!ready || B || (Q >= 0) == (W != 0)) return -1; int kind = 0, m = Q; if (Q < 0) { if (cnt(W) != 1) return -1; m = __builtin_ctzll(W); kind = m == 50 ? 1 : m == 42 ? 2 : m == 34 ? 3 : 0; if (!kind) return -1; } const Tab& T = TB[kind][N >= 0]; const int n = T.need[T.at(K, k, max(N, 0), m) * 64 + x]; return n == 255 ? -1 : n; }
static bool applies(int N, int Q, u64 W, u64 B) { (void)N; return ready && !B && ((Q >= 0 && !W) || (Q < 0 && (W == bit(50) || W == bit(42) || W == bit(34)))); }
}
