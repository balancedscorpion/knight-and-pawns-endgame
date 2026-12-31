/* White has his king, one man X (0 queen, 1 rook, 2 bishop, 3 knight) or none (4), and pawns V. Black's king moves, and his queen, if he has one; all his other men (squares O) stand still.
   Where doesn't White win? For each (K, k, X) a word over the squares of Black's queen. The bit of his king's own square stands for "no queen". If there is no X, there is a word for each (K, k).
   White's pawns move, too. If one becomes a new man while there is an X already, Black has to take him at once. The largest set that holds. */
#pragma once
/* qt4: as qt3, and what holds without Black's queen always comes from WALK, for each of White's men (a bit for each of his squares; without a man: bit 0).
   qt3: as qt2, but O are Black's pawns. When his queen is gone, they move: what the tables for pawn structures (WALK) say then counts, too. And White's king doesn't step where they attack him. */
#include <functional>
#include "queens.hpp"
static u64 BEY[64][64]; /* seen from a, the squares beyond b */
static u64 QALL[64];
/* the men a white pawn can become. With COVER the queen stands for the rook and the bishop, too: what holds against her moves holds against theirs. Then stalemate doesn't count against her. */
static const bool COVER = !getenv("COVER") || atoi(getenv("COVER"));
static const vector<int> KINDS = COVER ? vector<int>{0, 3} : vector<int>{0, 1, 2, 3};
static void initQT() { for (int a = 0; a < 64; a++) { QALL[a] = 0; for (int b = 0; b < 64; b++) BEY[a][b] = 0; for (int d = 0; d < 8; d++) { QALL[a] |= RAYQ[d][a]; for (u64 r = RAYQ[d][a]; r;) { const int b = pop(r); BEY[a][b] = RAYQ[d][a] & ~BETW[a][b] & ~bit(b); } } } }
static inline int t3(int K, int k, int X) { return K << 12 | k << 6 | X; }
static u64 lineX(int x, int s) { u64 a = 0; if (x == 3) return NA[s]; for (int d = 0; d < 8; d++) { const bool slant = d == 2 || d == 3 || d == 6 || d == 7; if ((x == 1 && slant) || (x == 2 && !slant)) continue; a |= RAYQ[d][s]; } return a; }
struct QT { int x; u64 V, O; vector<u64> b, w; int rounds = 0; }; /* b: Black to move, w: White to move. x = 4: no X, 4096 words */
/* no queen, Black to move: with a knight (x = 3) a word over his squares, without a man (x = 4) bit 0. Where does Black hold? */
static std::function<u64(int x, u64 V, u64 O, int K, int k)> WALK;
/* two white men, the knight on N and a new one (0 queen, 1 rook, 2 bishop, 3 knight) on Y, no white pawns: the squares of Black's queen where he holds. black: he is to move */
static std::function<u64(bool black, int y, u64 V, u64 O, int K, int k, int N, int Y)> PAIR;
struct QTs { struct Key { u64 V, O; int x; bool operator==(const Key& o) const { return V == o.V && O == o.O && x == o.x; } }; struct H { size_t operator()(const Key& t) const { u64 h = t.V * 0x9E3779B97F4A7C15ull; h ^= h >> 32; h += t.O; h *= 0xD6E8FEB86659FD93ull; h ^= h >> 32; return h + t.x; } };
  unordered_map<Key, shared_ptr<QT>, H> all; u64 LX[5][64]; QT none4, none3; /* what a missing table says */
  QTs() { for (int x = 0; x < 5; x++) for (int s = 0; s < 64; s++) LX[x][s] = x == 4 ? 0 : lineX(x, s); }
  void fill(u64 v) { none4.b.assign(4096, v); none4.w.assign(4096, v); none3.b.assign(1 << 18, v); none3.w.assign(1 << 18, v); }
  const QT* known(int x, u64 V, u64 O) const { auto i = all.find(Key{V, O, x}); return i == all.end() ? nullptr : i->second.get(); }
  const QT& get(int x, u64 V, u64 O) const { const QT* t = known(x, V, O); return t ? *t : x == 4 ? none4 : none3; }
  static int rank(const Key& k) { int r = 0; for (u64 a = k.V; a;) r += pop(a) / 8; return r; }
  static void needs(const Key& k, vector<Key>& out) { const u64 S = k.V | k.O; const bool none = k.x == 4; if (none && !k.V) return; for (u64 a = k.O; a;) out.push_back({k.V, k.O & ~bit(pop(a)), k.x}); for (u64 a = k.V; a;) out.push_back({k.V & ~bit(pop(a)), k.O, k.x}); if (!none) out.push_back({k.V, k.O, 4});
    for (u64 a = k.V; a;) { const int s = pop(a); auto become = [&](int t) { const u64 V2 = k.V & ~bit(s), O2 = k.O & ~bit(t); for (int y : KINDS) out.push_back({V2, O2, y}); if (!none) out.push_back({V2, O2, k.x}); }; for (u64 c = WPA[s] & k.O; c;) { const int t = pop(c); if (t < 56) out.push_back({(k.V & ~bit(s)) | bit(t), k.O & ~bit(t), k.x}); } if (has(S, s + 8)) continue; if (s >= 48) { become(s + 8); continue; } out.push_back({(k.V & ~bit(s)) | bit(s + 8), k.O, k.x}); if (s < 16 && !has(S, s + 16)) out.push_back({(k.V & ~bit(s)) | bit(s + 16), k.O, k.x}); } }
  struct Out { int t, mid; const QT* to; bool take; }; /* a pawn's way to another table */
  struct New { int s, t; bool take; const QT* to[4]; const QT* less; }; /* a pawn becomes a new man */
  void solve(QT& T) { const int x = T.x; const bool none = x == 4; const u64 V = T.V, O = T.O, S = V | O, wpa = pawnsW(V), opa = pawnsB(O); const size_t N = none ? 4096 : 1 << 18; T.b.assign(N, 0); T.w.assign(N, 0);
    auto id = [&](int K, int k, int X) { return none ? K << 6 | k : t3(K, k, X); };
    if (none && !V) { for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) if (K != k && !has(KA[K], k) && !has(S, K) && !has(S, k)) T.b[id(K, k, 0)] = T.w[id(K, k, 0)] = ~(S | bit(K)); return; }
    vector<pair<int, const QT*>> lessO, lessV; for (u64 a = O; a;) { const int t = pop(a); lessO.push_back({t, &get(x, V, O & ~bit(t))}); } for (u64 a = V; a;) { const int t = pop(a); lessV.push_back({t, &get(x, V & ~bit(t), O)}); }
    const QT* gone = none ? nullptr : &get(4, V, O); vector<Out> outs, qtake; vector<New> news;
    for (u64 a = V; a;) { const int s = pop(a); auto become = [&](int t, bool take) { New n{s, t, take, {}, nullptr}; const u64 V2 = V & ~bit(s), O2 = O & ~bit(t); for (int y : KINDS) n.to[y] = &get(y, V2, O2); if (!none) n.less = &get(x, V2, O2); news.push_back(n); };
      for (u64 c = s < 48 ? WPA[s] & ~S : 0; c;) { const int t = pop(c); qtake.push_back({t, -1, nullptr, true}); (void)t; }
      for (u64 c = WPA[s] & O; c;) { const int t = pop(c); if (t >= 56) become(t, true); else outs.push_back({t, -1, &get(x, (V & ~bit(s)) | bit(t), O & ~bit(t)), true}); }
      if (has(S, s + 8)) continue; if (s >= 48) { become(s + 8, false); continue; } outs.push_back({s + 8, -1, &get(x, (V & ~bit(s)) | bit(s + 8), O), false}); if (s < 16 && !has(S, s + 16)) outs.push_back({s + 16, s + 8, &get(x, (V & ~bit(s)) | bit(s + 16), O), false}); }
    /* from where a queen sees a square, if only the men that stand still are there; for a pawn's move: the same afterwards */
    auto seen = [&](u64 occ, vector<u64>& R) { R.resize(64); for (int s = 0; s < 64; s++) R[s] = qa(occ, s) & ~occ; }; vector<u64> R0; seen(S, R0); vector<vector<u64>> RO(outs.size()), RN(news.size()); for (size_t i = 0; i < outs.size(); i++) seen(outs[i].to->V | outs[i].to->O, RO[i]); for (size_t i = 0; i < news.size(); i++) { const u64 o = (S & ~bit(news[i].s)) | bit(news[i].t); seen(o, RN[i]); }
    vector<vector<u64>> RL(lessO.size()); for (size_t i = 0; i < lessO.size(); i++) seen(S & ~bit(lessO[i].first), RL[i]);
    vector<u64> XS(64, 0); if (!none) for (int X = 0; X < 64; X++) { if (x == 3) XS[X] = NA[X]; else for (int d = 0; d < 8; d++) { if (!(LX[x][X] & RAYQ[d][X])) continue; for (u64 r = RAYQ[d][X]; r;) { const int t = d < 4 ? __builtin_ctzll(r) : 63 - __builtin_clzll(r); r &= ~bit(t); XS[X] |= bit(t); if (has(S, t)) break; } } }
    /* the squares on which a man has to stand so that X doesn't attack t: all if it doesn't anyway. K is in the way, too */
    auto cover = [&](int K, int X, int t) -> u64 { if (none || !has(XS[X], t)) return ~0ull; if (x == 3) return 0; if (has(BETW[X][t], K)) return ~0ull; return BETW[X][t]; };
    auto legal = [&](int K, int k, int X) -> u64 { if (K == k || has(KA[K], k) || has(S, K) || has(S, k) || (!none && (X == K || X == k || has(S, X)))) return 0; return ~(S | bit(K) | (none ? 0 : bit(X))); };
    /* what never changes in White's moves: the ways out */
    vector<u64> fix(N, 0), walk((N >> 6) + 1, 0); u64 wk = 0; int wkFor = -1;
    for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) for (int X = 0; X < (none ? 1 : 64); X++) { const int i = id(K, k, X); u64 l = legal(K, k, X); T.b[i] = l; if (l && !has(opa, K)) { if (wkFor != (K << 6 | k)) { wkFor = K << 6 | k; wk = WALK(x, V, O, K, k); } if (none ? wk & 1 : has(wk, X)) walk[i >> 6] |= bit(i & 63); else T.b[i] = l & ~bit(k); } if (!l || has(wpa, k) || (!none && has(XS[X], k) && x == 3)) continue; const u64 bx = none ? 0 : bit(X); auto sight = [&](const vector<u64>& R, int K2, int X2) { return R[K2] & ~BEY[K2][k] & ~bit(k) & (none ? ~0ull : ~BEY[K2][X2]); };
      for (u64 a = wpa & l & ~bit(k); a;) { const int t = pop(a); if (t >= 56) { l &= ~bit(t); continue; } l &= ~bit(t); } /* a pawn takes the queen */
      for (size_t z = 0; z < lessO.size(); z++) { const int t = lessO[z].first; const QT* to = lessO[z].second; if (has(KA[K], t) && !has(KA[k], t)) l &= to->b[id(t, k, X)] | sight(RL[z], t, X); if (!none && has(XS[X], t) && !(x < 3 && (BETW[X][t] & (bit(K) | bit(k))))) l &= to->b[id(K, k, t)] | BETW[X][t] | (R0[K] & ~BEY[K][k] & ~bit(k) & ~BEY[K][t]); }
      for (size_t z = 0; z < outs.size() && l; z++) { const Out& e = outs[z]; const u64 path = bit(e.t) | (e.mid >= 0 ? bit(e.mid) : 0); if (path & (bit(K) | bit(k) | bx)) continue; l &= e.to->b[i] | sight(RO[z], K, X) | (e.take ? 0 : path); }
      for (size_t z = 0; z < news.size() && l; z++) { const New& e = news[z]; if (e.t == K || e.t == k || (!none && e.t == X)) continue; const u64 check = sight(RN[z], K, X), here = e.take ? 0 : bit(e.t); if (none) { for (int y : KINDS) l &= e.to[y]->b[t3(K, k, e.t)] | check | here; continue; }
        /* taken at once? */ u64 ok = 0; const u64 o = (S & ~bit(e.s)) | bit(e.t), V2 = V & ~bit(e.s); const bool guarded = has(KA[K], e.t) || has(pawnsW(V2), e.t); auto xsees = [&](int t, u64 occ) -> u64 { if (x == 3) return has(NA[X], t) ? 0 : ~0ull; if (!has(LX[x][X], t)) return ~0ull; if (BETW[X][t] & occ) return ~0ull; return BETW[X][t]; };
        if (has(KA[k], e.t) && !guarded) { const u64 g = e.less->w[id(K, e.t, X)] & xsees(e.t, (o & ~bit(e.t)) | bit(K)); ok |= (g & ~bit(e.t) & ~bit(k)) | (has(g, e.t) ? bit(k) : 0); } if (has(e.less->w[i], e.t)) { const u64 c = xsees(k, o | bit(K)); /* the queen leaves her square */ if (c == ~0ull || has(c, e.t)) ok |= sight(RN[z], e.t, X) & ~BEY[e.t][K]; }
        /* or he takes the other one, on X: then the new one is left, whatever he is */
        u64 both = ~0ull; const u64 oX = o | bit(K) | bit(k); const bool kX = has(KA[k], X) && !has(KA[K], X) && !has(pawnsW(V2), X); auto ysees = [&](int y, int t, u64 occ) -> u64 { if (y == 3) return has(NA[e.t], t) ? 0 : ~0ull; if (!has(LX[y][e.t], t)) return ~0ull; if (BETW[e.t][t] & occ) return ~0ull; return BETW[e.t][t]; };
        for (int y : KINDS) if (both & ~ok)  { u64 g = 0; if (kX) { const u64 a = e.to[y]->w[t3(K, X, e.t)] & ysees(y, X, S & ~bit(e.s) & ~bit(X) | bit(K)); g |= (a & ~bit(X) & ~bit(k)) | (has(a, X) ? bit(k) : 0); } if (!has(pawnsW(V2), k) && has(e.to[y]->w[t3(K, k, e.t)], X)) { const u64 c = ysees(y, k, (S & ~bit(e.s)) | bit(K)); if (c == ~0ull || has(c, X)) g |= qa(oX, X) & ~oX; } if (x == 3 && PAIR) g |= PAIR(true, y, V2, O & ~bit(e.t), K, k, X, e.t); both &= g; }
        ok |= both; l &= ok | check | here; }
      fix[i] = l; }
    /* from above */
    for (bool more = true; more;) { more = false; T.rounds++;
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { if (K == k || has(KA[K], k)) continue; for (int X = 0; X < (none ? 1 : 64); X++) { const int i = id(K, k, X); u64 l = T.rounds == 1 ? fix[i] : T.w[i]; if (!l) { T.w[i] = 0; continue; }
        for (u64 a = KA[K] & ~KA[k] & ~S & (none ? ~0ull : ~bit(X)); a && l;) { const int t = pop(a); const u64 w = T.b[id(t, k, X)]; l &= ((w | (R0[t] & ~BEY[t][k] & ~bit(k) & (none ? ~0ull : ~BEY[t][X]))) & ~bit(t)) | (has(w, k) ? bit(t) : 0); }
        if (!none && l) { const u64 stop = bit(K) | bit(k); const u64 r0 = R0[K] & ~BEY[K][k] & ~bit(k); for (u64 a = XS[X] & ~stop; a;) { const int t = pop(a); if (x < 3 && (BETW[X][t] & stop)) continue; if (has(S, t)) continue; const u64 w = T.b[id(K, k, t)]; l &= ((w | BETW[X][t] | (r0 & ~BEY[K][t])) & ~bit(t)) | (has(w, k) ? bit(t) : 0); } }
        T.w[i] = l; } }
      for (int K = 0; K < 64; K++) for (int k = 0; k < 64; k++) { if (K == k || has(KA[K], k) || has(opa, K)) continue; for (int X = 0; X < (none ? 1 : 64); X++) { const int i = id(K, k, X); const u64 now = T.b[i]; if (!now) continue; const u64 bx = none ? 0 : bit(X), occ = S | bit(K) | bit(k) | bx; u64 h = has(walk[i >> 6], i & 63) ? bit(k) : 0;
        for (u64 a = KA[k] & ~(O | KA[K] | bit(K)); a;) { const int t = pop(a); u64 g; if (has(V, t)) { if (has(pawnsW(V & ~bit(t)), t)) continue; g = 0; for (auto& e : lessV) if (e.first == t) g = e.second->w[id(K, t, X)] & (none ? ~0ull : x == 3 ? (has(NA[X], t) ? 0 : ~0ull) : cover(K, X, t)); } else if (has(wpa, t)) continue; else if (!none && t == X) g = gone->w[K << 6 | t]; else g = T.w[id(K, t, X)] & cover(K, X, t); h |= (g & ~bit(t) & ~bit(k)) | (has(g, t) ? bit(k) : 0); }
        if (!has(wpa, k)) { const u64 L = cover(K, X, k); h |= Queens::moveX(2, ~occ, T.w[i] & L & ~occ); for (auto& e : lessV) if (has(e.second->w[i] & L, e.first)) h |= qa(occ, e.first) & ~occ; if (!none && has(gone->w[K << 6 | k], X)) h |= qa(occ, X) & ~occ; }
        h = (h & ~bit(k)) | (has(walk[i >> 6], i & 63) ? bit(k) : 0); h &= now; if (h != now) T.b[i] = h, more = true; } } } }
};
