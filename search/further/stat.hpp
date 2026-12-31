/* stat.hpp: Black has two queens. One moves (q); the other one has just been made and stays where she is, on rank 1: there she is a bit of O (a pawn can't stand there).
   White has one man besides his king (x: 0 queen, 3 knight) or none (4), and pawns. b, w: a word for K, k, X (none: X = 0) with the squares of the queen that moves, where White doesn't win.
   In b the squares count, too, where White's king is attacked (he can't have gone there), and the squares of White's men: she has been taken there, and the other queen is left. */
#pragma once
#include "ex.hpp"
struct Stat { Ex& E; struct T { WordsP b, w; }; typedef tuple<int, u64, u64> K3; map<K3, T> all; std::recursive_mutex m; long made = 0; double secs = 0; Stat(Ex& e) : E(e) {}
  static int id(int x, int K, int k, int X) { return x == 4 ? K << 6 | k : K << 12 | k << 6 | X; }
  static int queenOf(u64 O) { return (O & 0xFF) ? __builtin_ctzll(O & 0xFF) : -1; }
  static u64 see(int x, int X, u64 occ) { return x == 4 ? 0 : x == 3 ? NA[X] : qa(occ, X); }
  /* a table with one queen: Black is to move */ WordsP plainB(int x, u64 V, u64 O) { const int i = E.b(x, V, O); return x == 4 ? WordsP(new Words(E.B[i].b4)) : E.half(i, false); }
  const T& make(int x, u64 V, u64 O) { std::lock_guard<std::recursive_mutex> l(m); const auto z = all.find({x, V, O}); if (z != all.end()) return z->second; T t = solve(x, V, O); made++; return all[{x, V, O}] = t; }
  T solve(int x, u64 V, u64 O) { const int v = queenOf(O); if (v < 0 || (x == 4 && !V)) { fprintf(stderr, "no table with two queens for %d %llx %llx\n", x, V, O); exit(1); } const bool none = x == 4; const size_t N = none ? 4096 : 1 << 18; const u64 S = V | O, P = O & ~0xFFull, opa = pawnsB(P), wpa = pawnsW(V); T r{WordsP(new Words(N, 0)), WordsP(new Words(N, 0))}; Words &B = *r.b, &W = *r.w, G(N, 0);
    struct Dep { int t; u64 path; WordsP p; }; vector<Dep> less, outs, takeV, push; const WordsP plain = plainB(x, V, O & ~bit(v)); less.push_back({v, 0, plain});
    for (u64 a = P; a;) { const int p = pop(a); less.push_back({p, 0, make(x, V, O & ~bit(p)).b}); }
    struct New { int t; WordsP q, n; }; vector<New> news; /* only if White has nothing else */
    for (u64 a = V; a;) { const int s = pop(a); const u64 R = V & ~bit(s); if (!none || R) takeV.push_back({s, 0, make(x, R, O).w}); if (s >= 48) { news.push_back({s + 8, none ? make(0, R, O).b : nullptr, none ? make(3, R, O).b : nullptr}); continue; }
      if (!has(S, s + 8)) { outs.push_back({s + 8, bit(s + 8), make(x, R | bit(s + 8), O).b}); if (s < 16 && !has(S, s + 16)) outs.push_back({s + 16, bit(s + 8) | bit(s + 16), make(x, R | bit(s + 16), O).b}); } for (u64 c = WPA[s] & P; c;) { const int t = pop(c); outs.push_back({t, 0, make(x, R | bit(t), O & ~bit(t)).b}); } }
    struct Hit { int t; WordsP w; /* null: White has nothing left */ }; vector<Hit> hits; const bool bare = !V; const WordsP gone = none || bare ? nullptr : make(4, V, O).w;
    for (u64 a = P; a;) { const int s = pop(a), t = s - 8; const u64 R = O & ~bit(s); if (t >= 8 && !has(S, t)) { push.push_back({t, bit(t), make(x, V, R | bit(t)).w}); if (s >= 48 && !has(S, t - 8) && !has(wpa, t)) push.push_back({t - 8, bit(t) | bit(t - 8), make(x, V, R | bit(t - 8)).w}); }
      for (u64 c = BPA[s]; c;) { const int t = pop(c); if (t < 8) continue; if (has(V, t)) { const u64 R2 = V & ~bit(t); if (!none || R2) push.push_back({t, 0, make(x, R2, R | bit(t)).w}); } else if (!has(S, t) && !none) hits.push_back({t, bare ? nullptr : make(4, V, R | bit(t)).w}); } }
    auto stands = [&](int K, int k, int X) { return K != k && !has(KA[K], k) && !has(S, K) && !has(S, k) && (none || (X != K && X != k && !has(S, X))); };
    for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int X = 0; X < (none ? 1 : 64); X++) { if (!stands(K, k, X)) continue; const int i = id(x, K, k, X); const u64 me = none ? 0 : bit(X), two = bit(K) | bit(k) | me, men = S | two; const u64 mine = none ? 0 : see(x, X, men);
      /* White is to move */ u64 l = ~men & ~wpa; if (has(wpa, k)) l = 0; if (x == 3 && has(NA[X], k)) l = 0; if (x == 0 && has(QALL[X], k) && !(BETW[X][k] & men)) l &= BETW[X][k];
      for (auto& e : less) if (l) { const int p = e.t; const Words& g = *e.p; auto at = [&](int K1, int X1) { const u64 o = (S & ~bit(p)) | bit(K1) | bit(k) | (none ? 0 : bit(X1)); return g[id(x, K1, k, X1)] | (p == v ? qa(o, K1) : 0); }; if (has(KA[K] & ~KA[k], p)) l &= at(p, X); if (x == 3 && has(NA[X], p)) l &= at(K, p); if (x == 0 && has(QALL[X], p) && !(BETW[X][p] & men)) l &= at(K, p) | BETW[X][p]; }
      for (auto& e : outs) if (l && !(e.path & two)) l &= (*e.p)[i] | e.path;
      for (auto& e : news) if (l && !has(two, e.t)) { u64 g = bit(e.t); if (none) g |= (*e.q)[id(0, K, k, e.t)] & (*e.n)[id(3, K, k, e.t)]; l &= g; } W[i] = l;
      /* Black is to move */ if (has(opa, K)) { B[i] = G[i] = ~0ull; continue; } const u64 vs = qa(men, v); u64 h = qa(men, K); const bool hit = has(vs, K); if (hit) h |= ~BETW[v][K];
      for (u64 a = KA[k] & ~KA[K] & ~O & ~bit(K); a;) { const int t = pop(a); if (has(V, t)) { for (auto& e : takeV) if (e.t == t) h |= (*e.p)[id(x, K, t, X)] & ~bit(t); if (none && V == bit(t)) h |= ~0ull; } else if (!none && t == X) h |= bare ? ~0ull : (*gone)[id(4, K, t, 0)] & ~bit(t); }
      if (!none && (bare || has((*gone)[id(4, K, k, 0)], X))) h |= qa(men, X); if (!none && bare && has(vs, X)) h |= ~BETW[v][X]; for (auto& e : takeV) if (has((*e.p)[i], e.t)) h |= qa(men, e.t); if (none && !(V & (V - 1))) { const int t = __builtin_ctzll(V); h |= qa(men, t); if (has(vs, t)) h |= ~BETW[v][t]; }
      for (auto& e : push) if (!(e.path & men)) h |= (*e.p)[i] & ~e.path; for (auto& e : hits) if (e.t == X) h |= e.w ? (*e.w)[id(4, K, k, 0)] : ~0ull;
      const u64 z = hit || has((*plain)[i], v) ? bit(K) | me : 0; B[i] = ~men | z; G[i] = (h & ~men) | z; }
    for (bool more = true; more;) { more = false;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int X = 0; X < (none ? 1 : 64); X++) { const int i = id(x, K, k, X); u64 l = W[i]; if (!l) continue; const u64 men = S | bit(K) | bit(k) | (none ? 0 : bit(X)); for (u64 a = KA[K] & ~KA[k] & ~men; a && l;) l &= B[id(x, pop(a), k, X)]; if (!none) for (u64 a = see(x, X, men) & ~men; a && l;) { const int t = pop(a); l &= B[id(x, K, k, t)] | (x == 0 ? BETW[X][t] : 0); } W[i] = l; }
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int X = 0; X < (none ? 1 : 64); X++) { const int i = id(x, K, k, X); u64 rest = B[i] & ~G[i]; if (!rest) continue; const u64 men = S | bit(K) | bit(k) | (none ? 0 : bit(X)); for (u64 a = KA[k] & ~KA[K] & ~men; a && rest;) { const int t = pop(a); rest &= ~W[id(x, K, t, X)] | bit(t); } if (rest) rest &= ~Queens::moveX(2, ~men, W[i] & ~men); if (rest) { B[i] &= ~rest; more = true; } } }
    return r; } };
