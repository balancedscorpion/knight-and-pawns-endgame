/* Queen and knight against queen, exact: for each (K, k, q, N) a word over the white queen's squares. ww: White to move and wins. bw: Black to move and White wins. */
#pragma once
#include "queens.hpp"
struct QN { vector<u64> ww, bw, LW, LB; const Queens* Z; int rounds = 0;
  static size_t a4(int K, int k, int q, int n) { return ((size_t)K << 18) | (k << 12) | (q << 6) | n; }
  static u64 sq3(const QX& T, int K, int k, int q, bool black) { return (black ? T.bw : T.ww)[at3(K, k, q)]; }
  void solve(Queens& Z, int threads) {
    const QX& Q0 = Z.get(0, 2); /* queen against queen */ const size_t N4 = 1ull << 24; ww.assign(N4, 0); bw.assign(N4, 0); LW.assign(N4, 0); LB.assign(N4, 0);
    auto par = [&](auto f) { atomic<int> next{0}; auto work = [&] { for (int K; (K = next++) < 64;) f(K); }; vector<thread> ts; for (int t = 1; t < threads; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join(); };
    /* White to move: Black isn't in check. Black to move: White isn't. */
    par([&](int K) { for (int k = 0; k < 64; k++) if (k != K && !has(KA[K], k)) for (int q = 0; q < 64; q++) if (q != K && q != k) for (int n = 0; n < 64; n++) { if (n == K || n == k || n == q) continue; const size_t i = a4(K, k, q, n); const u64 o = bit(K) | bit(k) | bit(q) | bit(n);
      if (!has(NA[n], k)) LW[i] = ~(o | qa(o, k)); u64 l = ~o; if (has(qa(o, q), K)) l &= BETW[q][K]; LB[i] = l; } });
    /* White takes the queen: with the knight, with the king, or with his queen, if she is safe there; then he wins unless it is stalemate */
    auto mateable = [&](int K, int k, int n, int Q) { /* Black, a bare king, to move against queen and knight: has he a move, and can't he take one of them? A knight or a queen that is taken: queen alone still wins */
      const u64 o = bit(K) | bit(n) | bit(Q); const u64 bad = KA[K] | NA[n] | qa(o | 0, Q); u64 go = KA[k] & ~bad & ~bit(K); const bool check = has(NA[n], k) || has(qa(o | bit(k), Q), k); if (!go) return check; if (has(go, Q)) return false; return true; };
    par([&](int K) { for (int k = 0; k < 64; k++) if (k != K) for (int q = 0; q < 64; q++) for (int n = 0; n < 64; n++) { const size_t i = a4(K, k, q, n); const u64 l = LW[i]; if (!l) continue; const u64 o = bit(K) | bit(k) | bit(q) | bit(n); u64 w = 0;
      if (has(NA[n], q)) for (u64 a = l; a;) { const int Q = pop(a); if (!has(NA[q], K) || 1) if (mateable(K, k, q, Q)) w |= bit(Q); }
      if (has(KA[K], q) && !has(KA[k], q)) for (u64 a = l & ~w; a;) { const int Q = pop(a); if (mateable(q, k, n, Q)) w |= bit(Q); }
      for (u64 a = l & ~w & qa(o, q); a;) { const int Q = pop(a); if (mateable(K, k, n, q)) w |= bit(Q); }
      ww[i] = w & l; } });
    for (rounds = 0; rounds < 200; rounds++) { atomic<bool> more{false};
      par([&](int K) { for (int k = 0; k < 64; k++) if (k != K && !has(KA[K], k)) for (int q = 0; q < 64; q++) if (q != K && q != k) for (int n = 0; n < 64; n++) { const size_t i = a4(K, k, q, n); u64 l = LB[i] & ~bw[i]; if (!l) continue; const u64 o = bit(K) | bit(k) | bit(q) | bit(n); u64 any = 0;
        for (int d = 0; d < 8 && l; d++) { u64 clear = ~0ull; for (u64 r = RAYQ[d][q]; r && l;) { const int t = d < 4 ? __builtin_ctzll(r) : 63 - __builtin_clzll(r); r &= ~bit(t); if (t == K || t == k) break;
          if (t == n) { /* the knight is taken: queen against queen */ const u64 L = clear & Queens::v_legal(&Q0, K, k, t); any |= L; l &= ~(L & ~Q0.ww[at3(K, k, t)]); break; }
          const size_t j = a4(K, k, t, n); any |= clear & LW[j]; l &= ~(clear & LW[j] & ~ww[j]); /* he takes the queen: no win any more */ if (has(clear & l, t) && !has(NA[n], k)) { any |= bit(t); l &= ~bit(t); } clear &= ~bit(t); } }
        for (u64 a = KA[k] & ~KA[K]; a && l;) { const int t = pop(a); if (t == K || t == q) continue; if (t == n) { const u64 L = Queens::v_legal(&Q0, K, t, q); any |= L; l &= ~(L & ~Q0.ww[at3(K, t, q)]); continue; }
          const size_t j = a4(K, t, q, n); any |= LW[j]; l &= ~(LW[j] & ~ww[j]); if (has(l, t) && !has(NA[n], t)) { any |= bit(t); l &= ~bit(t); } }
        if (!l) continue; const u64 check = has(NA[n], k) ? ~0ull : qa(o, k); l &= any | check; if (l) { bw[i] |= l; more = true; } } });
      if (!more) break; more = false;
      par([&](int K) { for (int k = 0; k < 64; k++) if (k != K) for (int q = 0; q < 64; q++) for (int n = 0; n < 64; n++) { const size_t i = a4(K, k, q, n); const u64 l = LW[i] & ~ww[i]; if (!l) continue; const u64 o = bit(K) | bit(k) | bit(q) | bit(n); u64 w = Queens::moveX(2, ~o, bw[i]); for (u64 a = NA[n] & ~o; a;) { const int t = pop(a); w |= bw[a4(K, k, q, t)] & ~bit(t); } for (u64 a = KA[K] & ~(o | KA[k]); a;) { const int t = pop(a); w |= bw[a4(t, k, q, n)] & ~bit(t); }
        w &= l; if (w) { ww[i] |= w; more = true; } } });
      if (!more) break; } }
};
