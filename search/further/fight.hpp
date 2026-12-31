/* Black has just got a new man on x (xt: 0 queen, 1 rook, 2 bishop, 3 knight). White to move wins by force: he takes the new man, or he gives checks until he can. */
#pragma once
struct Fight { u64 W, B; int K, k, Q, N, x, xt; };
static inline u64 raysTo(u64 occ, int t, int d0, int d1) { /* squares reached from t, the first man included; directions as in RAY */
  u64 a = 0;
  for (int d = d0; d < d1; d++) { u64 r = RAY[d][t], x = r & occ; if (x) { const int f = d < 4 ? __builtin_ctzll(x) : 63 - __builtin_clzll(x); r &= ~RAY[d][f]; } a |= r; }
  return a;
}
/* RAY: 0 up, 1 right, 2 up right, 3 up left, 4 down, 5 left, 6 down left, 7 down right */
static inline u64 straight(u64 occ, int t) { return raysTo(occ, t, 0, 2) | raysTo(occ, t, 4, 6); }
static inline u64 slanted(u64 occ, int t) { return raysTo(occ, t, 2, 4) | raysTo(occ, t, 6, 8); }
static inline u64 attacksX(u64 occ, int x, int xt) { return xt == 3 ? NA[x] : (xt != 2 ? straight(occ, x) : 0) | (xt != 1 ? slanted(occ, x) : 0); }
static inline u64 menOf(const Fight& p) { return p.W | p.B | bit(p.K) | bit(p.k) | (p.Q >= 0 ? bit(p.Q) : 0) | (p.N >= 0 ? bit(p.N) : 0) | (p.x >= 0 ? bit(p.x) : 0); }
static inline bool safeW(const Fight& p) { return !has(KA[p.k], p.K) && !has(pawnsB(p.B), p.K) && !(p.x >= 0 && has(attacksX(menOf(p), p.x, p.xt), p.K)); }
static inline bool safeB(const Fight& p) { return !has(KA[p.K], p.k) && !has(pawnsW(p.W), p.k) && !(p.N >= 0 && has(NA[p.N], p.k)) && !(p.Q >= 0 && has(attacksX(menOf(p), p.Q, 0), p.k)); }
static const int HOPEW = getenv("HOPEW") ? atoi(getenv("HOPEW")) : 0; /* only to find out what matters, not certain! 1: White can make a queen at once that can't be taken, and still has a knight or a pawn. 2: White already has a queen, and a knight or a pawn. */
static function<bool(const Fight&)> SURE; /* the exact tables of knights.hpp, if they are there */
static function<bool(const Fight&)> HOOK; /* what else is known about positions with a new man of Black's */
template <class Sure> struct Fighter {
  const Sure& sure; /* Black to move, no new man of his: does White win for certain? */
  int HOPEW = ::HOPEW; mutable bool hoped = false;
  bool white(const Fight& p, int d) const {
    const u64 occ = menOf(p);
    if (p.Q >= 0 && has(attacksX(occ, p.Q, 0), p.x)) { Fight n = p; n.Q = p.x; n.x = -1; if (safeW(n) && sure(n)) return true; }
    if (has(KA[p.K], p.x)) { Fight n = p; n.K = p.x; n.x = -1; if (safeW(n) && sure(n)) return true; }
    if (p.N >= 0 && has(NA[p.N], p.x)) { Fight n = p; n.N = p.x; n.x = -1; if (safeW(n) && sure(n)) return true; }
    for (u64 a = BPA[p.x] & p.W; a;) { const int s = pop(a); if (p.x >= 56) break; Fight n = p; n.W = (n.W & ~bit(s)) | bit(p.x); n.x = -1; if (safeW(n) && sure(n)) return true; }
    if (SURE && SURE(p)) return true;
    if (HOPEW & 4 && HOOK && HOOK(p)) return hoped = true;
    if (HOPEW & 2 && p.Q >= 0 && (p.N >= 0 || p.W) && !has(attacksX(occ, p.x, p.xt), p.Q)) return hoped = true;
    if (HOPEW & 1 && p.Q < 0) for (u64 a = p.W & 0x00FF000000000000ull; a;) { const int s = pop(a), y = s + 8; if (has(occ, y) || !(p.N >= 0 || p.W & ~bit(s))) continue; Fight n = p; n.W &= ~bit(s); n.Q = y; const u64 o = menOf(n); if (safeW(n) && !has(attacksX(o, n.x, n.xt), y) && !(has(KA[n.k], y) && !has(KA[n.K], y) && !(n.N >= 0 && has(NA[n.N], y)) && !has(pawnsW(n.W), y))) return hoped = true; }
    if (d == 0) return false;
    if (p.Q >= 0) for (u64 a = attacksX(occ, p.Q, 0) & attacksX(occ & ~bit(p.Q), p.k, 0) & ~(p.W | bit(p.K) | bit(p.k) | bit(p.x) | (p.N >= 0 ? bit(p.N) : 0)); a;) { const int y = pop(a); Fight n = p; n.Q = y; n.B &= ~bit(y); if (safeW(n) && black(n, d)) return true; }
    if (p.N >= 0) for (u64 a = NA[p.N] & NA[p.k] & ~(p.W | bit(p.K) | bit(p.x) | (p.Q >= 0 ? bit(p.Q) : 0)); a;) { const int y = pop(a); Fight n = p; n.N = y; n.B &= ~bit(y); if (safeW(n) && black(n, d)) return true; }
    if (p.Q < 0) for (u64 a = p.W & 0x00FF000000000000ull; a;) { const int s = pop(a); for (u64 b = (WPA[s] & (p.B | bit(p.x))) | (has(occ, s + 8) ? 0 : bit(s + 8)); b;) { const int y = pop(b); Fight n = p; n.W &= ~bit(s); n.B &= ~bit(y); n.Q = y; if (n.x == y) n.x = -1; if (!safeW(n)) continue;
      if (n.x < 0) { if (sure(n)) return true; continue; }
      if (has(attacksX(menOf(n), y, 0), n.k) && black(n, d)) return true; } }
    return false;
  }
  /* Black to move and in check: does he lose whatever he does? */
  bool black(const Fight& p, int d) const {
    const u64 occ = menOf(p), white_ = p.W | (p.Q >= 0 ? bit(p.Q) : 0) | (p.N >= 0 ? bit(p.N) : 0), own = p.B | bit(p.x);
    auto reply = [&](Fight n, int y) { if (n.Q == y) n.Q = -1; if (n.N == y) n.N = -1; n.W &= ~bit(y); return !safeB(n) || white(n, d - 1); };
    for (u64 a = KA[p.k] & ~own; a;) { const int y = pop(a); if (y == p.K) continue; Fight n = p; n.k = y; if (!reply(n, y)) return false; }
    for (u64 a = attacksX(occ, p.x, p.xt) & ~(own | bit(p.k) | bit(p.K)); a;) { const int y = pop(a); Fight n = p; n.x = y; if (!reply(n, y)) return false; }
    for (u64 a = p.B; a;) { const int s = pop(a); auto go = [&](int y) { Fight n = p; n.B = (n.B & ~bit(s)) | bit(y); if (y < 8) { /* the new man stays where he is: he may stand in the way of a check */ if (n.Q == y) n.Q = -1; if (n.N == y) n.N = -1; n.W &= ~bit(y); return !safeB(n); } return reply(n, y); };
      if (!has(occ, s - 8)) { if (!go(s - 8)) return false; if (s / 8 == 6 && !has(occ, s - 16) && !go(s - 16)) return false; }
      for (u64 b = BPA[s] & white_; b;) if (!go(pop(b))) return false; }
    return true;
  }
};
