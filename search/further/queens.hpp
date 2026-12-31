/* Exact tables for endings with new queens, as far as Black's defense needs them. "W" always means: White can win (or it isn't known that he can't).
   QX: Black has a queen (his own pawns are left out), White has a man X (knight or queen) or not, and pawns W.   ww: White to move, bw: Black to move. For each (K, k, q) a word over X.
   Q1: White has a queen and no pawns, Black has pawns and no queen.                                              For each (K, k) a word over the queen. */
#pragma once
#include "plus.hpp"
#include <mutex>
static u64 RAYQ[8][64];
static void initQ() { const int D[8][2] = {{0, 1}, {1, 0}, {1, 1}, {-1, 1}, {0, -1}, {-1, 0}, {-1, -1}, {1, -1}}; for (int d = 0; d < 8; d++) for (int s = 0; s < 64; s++) { RAYQ[d][s] = 0; for (int f = s % 8 + D[d][0], r = s / 8 + D[d][1]; f >= 0 && f < 8 && r >= 0 && r < 8; f += D[d][0], r += D[d][1]) RAYQ[d][s] |= bit(8 * r + f); } }
/* squares a queen on t reaches, the first man included */
static inline u64 qa(u64 occ, int t) { u64 a = 0; for (int d = 0; d < 8; d++) { u64 r = RAYQ[d][t], x = r & occ; if (x) { const int f = d < 4 ? __builtin_ctzll(x) : 63 - __builtin_clzll(x); r &= ~RAYQ[d][f]; } a |= r; } return a; }
/* the squares between two squares on a line, both left out */
static u64 BETW[64][64]; static void initBetween() { for (int a = 0; a < 64; a++) for (int d = 0; d < 8; d++) for (u64 r = RAYQ[d][a]; r;) { const int b = pop(r); BETW[a][b] = RAYQ[d][a] & ~RAYQ[d][b] & ~bit(b); } }
static inline int at3(int K, int k, int q) { return (K << 12) | (k << 6) | q; }
struct QX { u64 W; int kind; /* 0: no X, 1: knight, 2: queen */ vector<u64> ww, bw; once_flag once; };
struct Q1 { u64 V, B; vector<u64> ww, bw; once_flag once; };
struct Queens {
  Solver plain; /* knight and pawns against the bare king */
  unordered_map<u64, unique_ptr<QX>> qx[3]; struct Two { u64 V, B; bool operator==(const Two& o) const { return V == o.V && B == o.B; } }; struct TwoHash { size_t operator()(const Two& t) const { u64 x = t.V * 0x9E3779B97F4A7C15ull; x ^= x >> 32; x += t.B; x *= 0xD6E8FEB86659FD93ull; x ^= x >> 32; x *= 0xD6E8FEB86659FD93ull; return x ^ (x >> 32); } }; unordered_map<Two, unique_ptr<Q1>, TwoHash> q1; mutex lock, lock2; const vector<u64>* qnB = nullptr; /* queen and knight against queen, Black to move, if it's there (qn.hpp): then promotions are exact */ const Solver* all = nullptr; /* the search with all pawns: what is left when White's queen is taken */
  Queens() { plain.mode = NOT_WON; plain.winsOnly = true; }
  /* White has no queen, Black only his king; Black to move: can White win? word over the knight, or 0/~0 */
  u64 bare(u64 W, bool N, int K, int k) { if (!W) return 0; const Slice* s; { lock_guard<mutex> g(lock2); s = plain.find(W, 0, N); if (!s) { plain.run(W, 0, true, 1); s = plain.find(W, 0, N); } } if (s->bl.empty()) return 0; return N ? s->bl[at(K, k)] : has(s->bl[K], k) ? ~0ull : 0; }
  const QX& get(u64 W, int kind) { QX* T; { lock_guard<mutex> g(lock); auto& p = qx[kind][W]; if (!p) { p.reset(new QX); p->W = W; p->kind = kind; } T = p.get(); } call_once(T->once, [&] { char f[64]; snprintf(f, sizeof f, "qx/%d-%llx.bin", kind, (unsigned long long)W); const bool keep = kind == 2; /* these take long: once is enough */
      if (keep) if (FILE* h = fopen(f, "rb")) { T->ww.resize(1 << 18); T->bw.resize(1 << 18); const bool ok = fread(T->ww.data(), 8, 1 << 18, h) == 1 << 18 && fread(T->bw.data(), 8, 1 << 18, h) == 1 << 18; fclose(h); if (ok) return; }
      solve(*T); if (keep) { char g[80]; snprintf(g, sizeof g, "%s.%p", f, (void*)T); if (FILE* h = fopen(g, "wb")) { fwrite(T->ww.data(), 8, 1 << 18, h); fwrite(T->bw.data(), 8, 1 << 18, h); fclose(h); rename(g, f); } } }); return *T; }
  const QX* have(u64 W, int kind) const { auto i = qx[kind].find(W); return i == qx[kind].end() ? nullptr : i->second.get(); }
  static u64 moveX(int kind, u64 free, u64 set) { /* from where X gets to a square of the set over free squares */ if (kind == 1) return hop(set); if (kind == 0) return 0; u64 a = 0; const u64 A = 0xFEFEFEFEFEFEFEFEull, H = 0x7F7F7F7F7F7F7F7Full; auto go = [&](auto sh, u64 m) { u64 x = set; for (int i = 0; i < 7; i++) { x = sh(x) & m & free; if (!x) break; a |= x; } };
    go([](u64 x) { return x << 8; }, ~0ull); go([](u64 x) { return x >> 8; }, ~0ull); go([](u64 x) { return x << 1; }, A); go([](u64 x) { return x >> 1; }, H); go([](u64 x) { return x << 9; }, A); go([](u64 x) { return x >> 7; }, A); go([](u64 x) { return x << 7; }, H); go([](u64 x) { return x >> 9; }, H); return a; }
  static u64 hitsX(int kind, u64 occ, int t) { /* where X attacks t from, occ without X */ return kind == 1 ? NA[t] : kind == 2 ? qa(occ, t) & ~occ : 0; }
  void solve(QX& T) {
    const u64 W = T.W, wpa = pawnsW(W); const int kind = T.kind; const u64 ONE = kind ? ~0ull : 1; T.ww.assign(1 << 18, 0); T.bw.assign(1 << 18, 0);
    vector<pair<int, const QX*>> gone; for (u64 x = W; x;) { const int s = pop(x); gone.push_back({s, &get(W & ~bit(s), kind)}); } /* a pawn is taken */
    map<int, const QX*> queenAfter; if (qnB && kind == 0) for (u64 a = W & 0x00FF000000000000ull; a;) { const int s = pop(a); queenAfter[s] = &get(W & ~bit(s), 2); }
    const QX* less = kind ? &get(W, 0) : nullptr; struct Step { int s, t, mid; const QX* to; }; vector<Step> steps; for (u64 x = W; x;) { const int s = pop(x); if (s >= 48 || has(W, s + 8)) continue; steps.push_back({s, s + 8, -1, &get((W & ~bit(s)) | bit(s + 8), kind)}); if (s < 16 && !has(W, s + 16)) steps.push_back({s, s + 16, s + 8, &get((W & ~bit(s)) | bit(s + 16), kind)}); }
    /* where X may stand: White to move (Black isn't in check), Black to move (White isn't) */
    auto legalW = [&](int K, int k, int q) -> u64 { if (K == k || K == q || k == q || has(W, K) || has(W, k) || has(W, q) || has(KA[K], k) || has(wpa, k)) return 0; if (!kind) return 1; const u64 o = W | bit(K) | bit(k) | bit(q); return ~(o | (kind == 1 ? NA[k] : qa(o, k))); };
    auto legalB = [&](int K, int k, int q) -> u64 { if (K == k || K == q || k == q || has(W, K) || has(W, k) || has(W, q) || has(KA[K], k)) return 0; const u64 o = W | bit(K) | bit(k) | bit(q); u64 l = kind ? ~o : 1; if (has(qa(o, q), K)) l &= kind ? BETW[q][K] : 0; return l; };
    vector<u64> LW(1 << 18), LB(1 << 18), out(1 << 18); for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int q = 0; q < 64; q++) { LW[at3(K, k, q)] = legalW(K, k, q); LB[at3(K, k, q)] = legalB(K, k, q); }
    /* White's ways out: he takes the queen, moves a pawn, gets a queen */
    for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int q = 0; q < 64; q++) { const int i = at3(K, k, q); const u64 l = LW[i]; if (!l) continue; u64 w = 0; const u64 o = W | bit(K) | bit(k) | bit(q);
      if (has(KA[K], q) && !has(KA[k], q)) w |= kind == 2 ? ~0ull : bare(W, kind == 1, q, k);
      if (kind == 1 && (l & NA[q])) { if (has(bare(W, true, K, k), q)) w |= NA[q]; } if (kind == 2) w |= hitsX(2, o, q);
      for (u64 a = BPA[q] & W; a;) { const int s = pop(a); if (q >= 56) { w |= ONE; continue; } if (kind == 2) w |= ~0ull; else w |= bare((W & ~bit(s)) | bit(q), kind == 1, K, k); }
      for (auto& e : steps) { if (e.t == K || e.t == k || e.t == q || e.mid == K || e.mid == k || e.mid == q) continue; u64 b = e.to->bw[i]; if (kind) b &= ~(bit(e.t) | (e.mid >= 0 ? bit(e.mid) : 0)); w |= b; }
      for (u64 a = W & 0x00FF000000000000ull; a;) { const int s = pop(a), t = s + 8; if (t == K || t == k || t == q || has(W, t)) continue; const u64 V = W & ~bit(s), o2 = (o & ~bit(s)); /* White's king mustn't be in check then */
        u64 ok = kind ? ~bit(t) : 1; if (has(qa(o2 | bit(t), q), K)) ok &= kind ? BETW[q][K] & ~bit(t) : 0; const QX* v = nullptr; for (auto& g : gone) if (g.first == s) v = g.second;
        /* Black takes the new queen, if he can and if that holds */
        u64 holds = 0; if (has(qa(o2, q), t)) { const u64 clear = kind ? ~BETW[q][t] : 1; holds |= clear & ~v->ww[at3(K, k, t)] & v_legal(v, K, k, t); }
        if (has(KA[k], t) && !has(KA[K], t) && !has(pawnsW(V), t)) { u64 open = kind == 1 ? ~NA[t] : kind == 2 ? ~qa(o2, t) : 1; holds |= open & ~v->ww[at3(K, t, q)] & v_legal(v, K, t, q); }
        if (qnB && kind == 1 && !V) { for (u64 a = ok & l & ~w; a;) { const int n = pop(a); if (has((*qnB)[((size_t)K << 18) | (k << 12) | (q << 6) | n], t)) w |= bit(n); } continue; }
        if (qnB && kind == 0) { if (ok && has(queenAfter.at(s)->bw[i], t)) w |= 1; continue; }
        w |= ok & ~holds; }
      out[i] = w & l; T.ww[i] = out[i]; }
    /* round after round. todo: where Black has to look again */
    for (int round = 0; round < 200; round++) { bool more = false;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int q = 0; q < 64; q++) { const int i = at3(K, k, q); u64 l = LB[i] & ~T.bw[i]; if (!l) continue; const u64 o = W | bit(K) | bit(k) | bit(q); u64 any = 0;
        /* the queen's moves: first those that are quick to refute the claim */
        for (int d = 0; d < 8 && l; d++) { u64 clear = ONE; for (u64 r = RAYQ[d][q]; r && l;) { const int t = d < 4 ? __builtin_ctzll(r) : 63 - __builtin_clzll(r); r &= ~bit(t); if (t == K || t == k) break; if (has(W, t)) { for (auto& g : gone) if (g.first == t) { const u64 L = v_legal(g.second, K, k, t); any |= clear & L; l &= ~(clear & L & ~g.second->ww[at3(K, k, t)]); } break; }
            const int j = at3(K, k, t); any |= clear & LW[j]; l &= ~(clear & LW[j] & ~T.ww[j]); if (kind) { if (has(clear & l, t)) { if (v_legal(less, K, k, t)) { any |= bit(t); if (!less->ww[at3(K, k, t)]) l &= ~bit(t); } } clear &= ~bit(t); } } }
        for (u64 a = KA[k]; a && l;) { const int t = pop(a); if (t == K || t == q || has(KA[K], t)) continue; if (has(W, t)) { for (auto& g : gone) if (g.first == t) { const u64 L = v_legal(g.second, K, t, q); any |= L; l &= ~(L & ~g.second->ww[at3(K, t, q)]); } continue; }
          const int j = at3(K, t, q); any |= LW[j]; l &= ~(LW[j] & ~T.ww[j]); if (kind && has(l, t) && v_legal(less, K, t, q)) { any |= bit(t); if (!less->ww[at3(K, t, q)]) l &= ~bit(t); } }
        if (!l) continue; const u64 check = has(wpa, k) ? ONE : kind ? hitsX(kind, o, k) : 0; l &= any | check; if (l) { T.bw[i] |= l; more = true; } }
      if (!more) break; more = false;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int q = 0; q < 64; q++) { const int i = at3(K, k, q); const u64 l = LW[i] & ~T.ww[i]; if (!l) continue; u64 w = moveX(kind, ~(W | bit(K) | bit(k) | bit(q)), T.bw[i]); for (u64 a = KA[K] & ~(W | bit(k) | bit(q)); a;) { const int t = pop(a); u64 b = T.bw[at3(t, k, q)]; if (kind) b &= ~bit(t); w |= b; } w &= l; if (w) { T.ww[i] |= w; more = true; } }
      if (!more) break; }
  }
  /* legal with White to move, in another structure */
  static u64 v_legal(const QX* v, int K, int k, int q) { const u64 W = v->W; if (K == k || K == q || k == q || has(W, K) || has(W, k) || has(W, q) || has(KA[K], k) || has(pawnsW(W), k)) return 0; if (!v->kind) return 1; const u64 o = W | bit(K) | bit(k) | bit(q); return ~(o | (v->kind == 1 ? NA[k] : qa(o, k))); }
  /* White has a queen and pawns V, Black pawns B and no queen */
  const Q1& pawns(u64 V, u64 B) { Q1* T; { lock_guard<mutex> g(lock); auto& p = q1[Two{V, B}]; if (!p) { p.reset(new Q1); p->V = V; p->B = B; } T = p.get(); } call_once(T->once, [&] { solve(*T); }); return *T; }
  /* she has been taken, White to move */
  bool lost(u64 V, u64 B, int K, int k) const { if (!V) return false; const Slice* s = all ? all->find(V, B, false) : nullptr; if (!s || s->ww.empty()) return true; return has(s->ww[K], k); }
  void solve(Q1& T) {
    const u64 V = T.V, B = T.B, P = V | B, bpa = pawnsB(B), wpa = pawnsW(V); T.ww.assign(4096, 0); T.bw.assign(4096, 0);
    struct Gone { int s; const Q1* to; }; vector<Gone> goneB, goneV; for (u64 x = B; x;) { const int s = pop(x); goneB.push_back({s, &pawns(V, B & ~bit(s))}); } for (u64 x = V; x;) { const int s = pop(x); goneV.push_back({s, &pawns(V & ~bit(s), B)}); }
    struct Step { int s, t, mid; const Q1* to; }; vector<Step> stepB, stepV, takeV, takeB;
    for (u64 x = B; x;) { const int s = pop(x); for (u64 a = BPA[s] & V; a;) { const int t = pop(a); if (t >= 8) takeB.push_back({s, t, -1, &pawns(V & ~bit(t), (B & ~bit(s)) | bit(t))}); } if (s < 16 || has(P, s - 8)) continue; stepB.push_back({s, s - 8, -1, &pawns(V, (B & ~bit(s)) | bit(s - 8))}); if (s >= 48 && !has(P, s - 16)) stepB.push_back({s, s - 16, s - 8, &pawns(V, (B & ~bit(s)) | bit(s - 16))}); }
    for (u64 x = V; x;) { const int s = pop(x); if (s >= 48) continue; for (u64 a = WPA[s] & B; a;) { const int t = pop(a); takeV.push_back({s, t, -1, &pawns((V & ~bit(s)) | bit(t), B & ~bit(t))}); } if (has(P, s + 8)) continue; stepV.push_back({s, s + 8, -1, &pawns((V & ~bit(s)) | bit(s + 8), B)}); if (s < 16 && !has(P, s + 16)) stepV.push_back({s, s + 16, s + 8, &pawns((V & ~bit(s)) | bit(s + 16), B)}); }
    const QX& both = get(V, 2); auto lw = [&](u64 V, u64 B, int K, int k) -> u64 { const u64 P = V | B; if (K == k || has(P, K) || has(P, k) || has(KA[K], k) || has(pawnsW(V), k)) return 0; const u64 o = P | bit(K) | bit(k); return ~(o | qa(o, k)); }; auto lb = [&](u64 V, u64 B, int K, int k) -> u64 { const u64 P = V | B; if (K == k || has(P, K) || has(P, k) || has(KA[K], k) || has(pawnsB(B), K)) return 0; return ~(P | bit(K) | bit(k)); };
    vector<u64> LW(4096), LB(4096), hold(4096), any(4096); for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { const int i = at(K, k); LW[i] = lw(V, B, K, k); LB[i] = lb(V, B, K, k); }
    for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { const int i = at(K, k); const u64 o = P | bit(K) | bit(k);
      if (LW[i]) { u64 w = 0; for (auto& g : goneB) { if (has(KA[K], g.s)) w |= g.to->bw[at(g.s, k)] & ~bit(g.s) & lb(V, B & ~bit(g.s), g.s, k); if (has(g.to->bw[i], g.s)) w |= qa(o, g.s) & ~o; }
        for (auto& e : stepV) if (e.t != K && e.t != k && e.mid != K && e.mid != k) w |= e.to->bw[i] & ~(bit(e.t) | (e.mid >= 0 ? bit(e.mid) : 0)); for (auto& e : takeV) if (e.t != K && e.t != k) w |= e.to->bw[i];
        if (!has(bpa, K)) for (u64 x = V & 0x00FF000000000000ull; x;) { const int s = pop(x), t = s + 8; if (t != K && t != k && !has(P, t)) w |= ~bit(t); if (WPA[s] & B) w = ~0ull; } /* a second queen */
        T.ww[i] = w & LW[i]; }
      if (!LB[i]) continue;
      for (auto& e : stepB) { if (e.t == K || e.t == k || e.mid == K || e.mid == k) continue; const u64 c = ~(bit(e.t) | (e.mid >= 0 ? bit(e.mid) : 0)), L = c & lw(V, e.to->B, K, k); any[i] |= L; hold[i] |= L & ~e.to->ww[i]; }
      for (auto& e : takeB) { const u64 L = lw(e.to->V, e.to->B, K, k); any[i] |= L; hold[i] |= L & ~e.to->ww[i]; }
      for (u64 x = B & 0xFF00ull; x;) { const int s = pop(x), t = s - 8; if (t != K && t != k && !has(P, t)) { const u64 L = v_legal(&both, K, k, t) & ~B; any[i] |= L; hold[i] |= L & ~both.ww[at3(K, k, t)]; } }
      for (u64 x = B; x;) { const int s = pop(x); for (u64 a = BPA[s] & LB[i]; a;) { const int t = pop(a); if (has(wpa, k)) continue; any[i] |= bit(t); if (t < 8 || !lost(V, (B & ~bit(s)) | bit(t), K, k)) hold[i] |= bit(t); } } }
    for (int round = 0; round < 400; round++) { bool more = false;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { const int i = at(K, k); u64 l = LB[i] & ~hold[i] & ~T.bw[i]; if (!l) continue; u64 a = any[i]; for (u64 x = KA[k] & ~(B | KA[K]); x && l;) { const int t = pop(x); if (t == K) continue; if (has(V, t)) { for (auto& g : goneV) if (g.s == t) { const u64 L = lw(g.to->V, B, K, t); a |= L; l &= ~(L & ~g.to->ww[at(K, t)]); } continue; } const int j = at(K, t); a |= LW[j]; l &= ~(LW[j] & ~T.ww[j]); if (has(l, t) && !has(wpa, t)) { a |= bit(t); if (!lost(V, B, K, t)) l &= ~bit(t); } } l &= a | qa(P | bit(K) | bit(k), k) | (has(wpa, k) ? ~0ull : 0); if (l) { T.bw[i] |= l; more = true; } }
      if (!more) break; more = false;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { const int i = at(K, k); const u64 l = LW[i] & ~T.ww[i]; if (!l) continue; u64 w = moveX(2, ~(P | bit(K) | bit(k)), T.bw[i]); for (u64 a = KA[K] & ~(P | bit(k)); a;) { const int t = pop(a); w |= T.bw[at(t, k)] & ~bit(t); } w &= l; if (w) { T.ww[i] |= w; more = true; } }
      if (!more) break; }
  }
};
