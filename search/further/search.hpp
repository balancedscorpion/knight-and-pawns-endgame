/* The solver of the Lean project once more, in C++, to try things out quickly. White: king, pawns W, a third man X (knight or queen), knights S that stand still. Black: king, pawns B.
   For each pair of king squares a word over X's square: White wins for sure. X on the king's square: X is gone. */
#pragma once
#include <functional>
#include "sets2.hpp"
static u64 RAY[8][64], LINES[64];
static void init3() {
  init(); const int D[8][2] = {{0, 1}, {1, 0}, {1, 1}, {-1, 1}, {0, -1}, {-1, 0}, {-1, -1}, {1, -1}}; /* file, rank: the first four go up in number */
  for (int d = 0; d < 8; d++) for (int s = 0; s < 64; s++) { RAY[d][s] = 0; for (int f = s % 8 + D[d][0], r = s / 8 + D[d][1]; f >= 0 && f < 8 && r >= 0 && r < 8; f += D[d][0], r += D[d][1]) RAY[d][s] |= bit(8 * r + f); }
  for (int s = 0; s < 64; s++) { LINES[s] = 0; for (int d = 0; d < 8; d++) LINES[s] |= RAY[d][s]; }
}
/* all empty squares from which a queen reaches t: up to the first man, without him */
static inline u64 rays(u64 occ, int t) {
  u64 a = 0;
  for (int d = 0; d < 4; d++) { u64 r = RAY[d][t], x = r & occ; if (x) { const int f = __builtin_ctzll(x); r &= ~(RAY[d][f] | bit(f)); } a |= r; }
  for (int d = 4; d < 8; d++) { u64 r = RAY[d][t], x = r & occ; if (x) { const int f = 63 - __builtin_clzll(x); r &= ~(RAY[d][f] | bit(f)); } a |= r; }
  return a;
}
#include "fight.hpp"
static int envi(const char* n, int d) { const char* v = getenv(n); return v ? atoi(v) : d; }
struct Flags {
  int LIMIT = envi("LIMIT", 49); /* rounds at most */
  bool EP = getenv("NOEP") == nullptr;   /* White takes in passing */
  bool EP2 = getenv("NOEP2") == nullptr; /* White's pawn goes two squares although Black can take it in passing */
  int FIGHT = envi("FIGHT", 0), FEW = envi("FEW", 2), LEFT = envi("LEFT", 9), UNDER = getenv("UNDER") ? 4 : 1; bool QUICK = getenv("SLOW") == nullptr; int HOPEW = envi("HOPEW", 0);
  bool TAKES = getenv("NOTAKES") == nullptr; /* a pawn may take the knight */
  bool GONE = getenv("NOGONE") == nullptr;   /* what is left when the queen is taken */
};
static atomic<long> TRIED{0}, WON_{0};
struct Key { u64 W, B, S; bool q; bool l = false; bool operator==(const Key& o) const { return W == o.W && B == o.B && S == o.S && q == o.q && l == o.l; } };
struct Hash { size_t operator()(const Key& k) const { u64 h = k.W * 0x9E3779B97F4A7C15ull; h ^= h >> 29; h = (h ^ k.B) * 0xBF58476D1CE4E5B9ull; h ^= h >> 32; h = (h ^ k.S ^ k.q ^ (u64)k.l << 40) * 0x94D049BB133111EBull; return h ^ h >> 29; } };
struct Table { Key m; int prog, rounds = 0; vector<u64> w, b; bool asked = false; vector<uint8_t> top; /* a new queen can only stand on rank 8 */ };
struct Policy {
  int waitFrom = 9;   /* White's pawns wait while Black has that many pawns */
  int queenMax = 9;   /* a new queen only if Black has no more pawns than that */
  bool twice = true;  /* double steps */
  vector<int> posts;  /* where the knight may stand while a pawn becomes a queen */
  int far = 99;       /* structures in which Black's pawns have gone more steps than this in all aren't looked at: they count as failures */
  bool look(const Key& m) const { int a = 0; for (u64 x = m.B; x;) a += 6 - pop(x) / 8; return a <= far; }
  int guard = getenv("GUARD") ? atoi(getenv("GUARD")) : 0; int deep = getenv("DEEP") ? atoi(getenv("DEEP")) : 2;
  u64 where(u64 B) const { u64 p = 0; for (int x : posts) p |= bit(x); for (u64 b = B; b;) { const int s = pop(b); if (s / 8 + 1 > guard) continue; for (int r = 0; r < deep; r++) { const int q = 8 * r + s % 8; if (q < s) p |= bit(q) | NA[q]; } } return p; }
  int high = 2;       /* until then they don't step beyond this rank */
  bool step(const Key& target) const { return cnt(target.B) < waitFrom || (high < 8 && !(target.W >> (8 * high))); }
};
static atomic<long> USE[64];
struct Rec { vector<uint8_t> w, b; }; /* the round in which a position was won. 255: not at all */
struct Third {
  Flags opt; bool keep = false; /* keep all tables */
  function<void(const Table&)> after; Policy P; unordered_map<Key, unique_ptr<Table>, Hash> all;
  static Key without(Key m, int t) { m.W &= ~bit(t); m.B &= ~bit(t); m.S &= ~bit(t); return m; }
  static Key moveW(Key m, int s, int t) { m.W = (m.W & ~bit(s)) | bit(t); return m; }
  static Key moveB(Key m, int s, int t) { m.B = (m.B & ~bit(s)) | bit(t); return m; }
  /* Black's pawn goes s -> s-16, White's pawn e next to it takes it in passing and lands on s-8. (BPA[s-8]: the squares from which White takes there.) */
  static Key epW(Key m, int s, int e) { m.B &= ~bit(s); m.W = (m.W & ~bit(e)) | bit(s - 8); return m; }
  /* White's pawn goes s -> s+16, Black's pawn e takes it in passing and lands on s+8 */
  static Key epB(Key m, int s, int e) { m.W &= ~bit(s); m.B = (m.B & ~bit(e)) | bit(s + 8); return m; }
  static u64 occ(const Key& m) { return m.W | m.B | m.S; }
  static u64 guard(const Key& m) { u64 g = pawnsW(m.W); for (u64 x = m.S; x;) g |= NA[pop(x)]; return g; }
  static int progress(const Key& m) { int p = (m.q ? 10000 : 0) + 100 * (20 - cnt(m.W) - cnt(m.B) - cnt(m.S)); for (u64 x = m.W; x;) p += pop(x) / 8; for (u64 x = m.B; x;) p += 7 - pop(x) / 8; return p; }
  Third* base = nullptr; vector<unique_ptr<Third>> sub; /* sub: one solver for each square of the standing knight */
  Table* find(const Key& m) const { if (m.q && m.S && !sub.empty()) return sub[__builtin_ctzll(m.S)]->find(m); auto i = all.find(m); return i == all.end() ? (base && !(m.q && m.S) ? base->find(m) : nullptr) : i->second.get(); }
  static Key gone(const Key& m) { return m.S ? Key{m.W, m.B, 0, false, false} : Key{m.W, m.B, 0, false, true}; } /* she has been taken: the knight that stood still, or nothing, is left */
  template <class F> void next(const Key& m, F add) const {
    const u64 men = occ(m);
    if (opt.GONE && m.q && m.W) add(gone(m));
    for (u64 x = m.W | m.S; x;) add(without(m, pop(x)));
    for (u64 x = m.B; x;) add(without(m, pop(x)));
    for (u64 x = m.B; x;) { const int s = pop(x); if (s < 16) continue;
      if (!has(men, s - 8)) { add(moveB(m, s, s - 8)); if (s / 8 == 6 && !has(men, s - 16)) { add(moveB(m, s, s - 16)); if (opt.EP) for (u64 a = BPA[s - 8] & m.W; a;) add(epW(m, s, pop(a))); } }
      for (u64 a = BPA[s]; a;) { const int t = pop(a); if (has(m.W | m.S, t)) add(moveB(without(m, t), s, t)); else if (opt.TAKES && !m.l && !m.q && !has(m.B, t)) { Key n = moveB(m, s, t); n.l = true; add(n); } } }
    for (u64 x = m.W; x;) { const int s = pop(x); for (u64 a = WPA[s] & m.B; a;) { const int t = pop(a); add(moveW(without(m, t), s, t)); }
      if (s >= 56 || has(men, s + 8)) continue;
      if (s < 48) { if (P.step(moveW(m, s, s + 8))) add(moveW(m, s, s + 8)); if (P.twice && s / 8 == 1 && !has(men, s + 16) && (opt.EP2 || !has(pawnsB(m.B), s + 8)) && P.step(moveW(m, s, s + 16))) { add(moveW(m, s, s + 16)); if (opt.EP2) for (u64 a = WPA[s + 8] & m.B; a;) add(epB(m, s, pop(a))); } }
      else if (!m.q && !m.S && cnt(m.B) <= P.queenMax) { Key n = without(m, s); n.q = true; n.S = 0; n.l = false; add(n); if (!m.l) for (u64 y = P.where(m.B) & ~men & ~bit(s + 8); y;) { n.S = bit(pop(y)); add(n); } } }
  }
  void enumerate(const vector<Key>& from) {
    vector<Key> todo = from;
    while (!todo.empty()) { const Key m = todo.back(); todo.pop_back(); if ((!m.W && !m.q) || !P.look(m)) continue; if (base && base->all.count(m)) continue; auto& p = all[m]; if (p) continue; p.reset(new Table{m, progress(m), 0, {}, {}}); next(m, [&](const Key& n) { todo.push_back(n); }); }
  }
  static inline u64 hitsOf(bool q, u64 occ, int K, int t) { return q ? rays(occ | bit(K), t) : NA[t] & ~bit(K); }
  static inline u64 along(u64 b, int K, int t) { return (b & ~(bit(K) | bit(t))) | (has(b, t) ? bit(K) : 0); }
  static inline u64 rd(const vector<u64>* v, int i) { return v ? (*v)[i] : 0; }
  const vector<u64>* W(const Key& m) const { auto* t = find(m); return t ? &t->w : nullptr; }
  const vector<u64>* B(const Key& m) const { auto* t = find(m); return t ? &t->b : nullptr; }
  struct Way { int t; u64 path, occ, check; const vector<u64>* table; const vector<u64>* ep[2] = {nullptr, nullptr}; u64 g[2] = {0, 0}; int n = 0; };
  struct Sure { const Third& S; bool operator()(const Fight& p) const {
    const Table* t = p.Q >= 0 ? S.find({p.W, p.B, p.N >= 0 ? bit(p.N) : 0, true}) : p.N >= 0 ? S.find({p.W, p.B, 0, false}) : S.find({p.W, p.B, 0, false, true});
    if (!t || t->b.empty()) return false; return has(t->b[at(p.K, p.k)], p.Q >= 0 ? p.Q : p.N >= 0 ? p.N : p.K); } };
  /* Black's pawn has just become a new man on t */
  bool fights(const Key& m, int t, int K, int k, int X) const { Sure sure{*this}; Fighter<Sure> Fi{sure, opt.HOPEW}; const bool none = X == K; const int S = m.S ? __builtin_ctzll(m.S) : -1; TRIED++;
    for (int xt = 0; xt < opt.UNDER; xt++) if (!Fi.white({m.W, m.B & ~bit(t + 8), K, k, m.q && !none ? X : -1, m.q ? S : none ? -1 : X, t, xt}, opt.FIGHT)) return false; WON_++; return true; }
  /* known: the result, if it is known already and only the rounds are asked for */
  void solve(Table& T, Rec* rec = nullptr, const Table* known = nullptr) const {
    const Key m = T.m; const bool q = m.q; const u64 men = occ(m), g = guard(m), c = pawnsB(m.B); const u64 ALL = ~0ull;
    vector<Way> eK, eP, eC, eX, eQ, eT, eW; struct New { int t; u64 path; const uint8_t* top; }; vector<New> eN; vector<int> steps;
    for (u64 x = m.W | m.S; x;) { const int t = pop(x); eK.push_back({t, 0, men & ~bit(t), g, W(without(m, t))}); }
    for (u64 x = m.B; x;) { const int s = pop(x);
      if (s >= 8 && !has(men, s - 8)) { steps.push_back(s - 8);
        if (s >= 16) { eP.push_back({s - 8, bit(s - 8), occ(moveB(m, s, s - 8)), 0, W(moveB(m, s, s - 8))}); if (s / 8 == 6 && !has(men, s - 16)) { eP.push_back({s - 16, bit(s - 8) | bit(s - 16), occ(moveB(m, s, s - 16)), 0, W(moveB(m, s, s - 16))}); if (opt.EP) for (u64 a = BPA[s - 8] & m.W; a;) { Way& e = eP.back(); e.ep[e.n++] = B(epW(m, s, pop(a))); } } }
        else eQ.push_back({s - 8, 0, occ(without(m, s)), pawnsB(m.B & ~bit(s)), B(without(m, s))}); }
      for (u64 a = BPA[s]; a;) { const int t = pop(a);
        if (has(m.W | m.S, t)) { const Key n = moveB(without(m, t), s, t); eC.push_back({t, 0, occ(n), guard(n), s < 16 ? nullptr : W(n)}); }
        else if (!has(men, t)) { if (s < 16) eX.push_back({t, bit(t), 0, pawnsB(m.B & ~bit(s)), B(without(m, s))}); else { Key n = moveB(m, s, t); n.l = !m.q; if (m.l) continue; eX.push_back({t, 0, 0, 0, opt.TAKES ? W(n) : nullptr}); } } } }
    for (u64 x = m.B; x;) { const int t = pop(x); eT.push_back({t, 0, men, 0, B(without(m, t))}); }
    for (u64 x = m.W; x;) { const int s = pop(x); for (u64 a = WPA[s] & m.B; a;) { const int t = pop(a); eW.push_back({t, 0, 0, 0, B(moveW(without(m, t), s, t))}); }
      if (s >= 56 || has(men, s + 8)) continue;
      if (s < 48) { eW.push_back({s + 8, bit(s + 8), 0, 0, B(moveW(m, s, s + 8))}); if (P.twice && s / 8 == 1 && !has(men, s + 16) && (opt.EP2 || !has(c, s + 8))) { eW.push_back({s + 16, bit(s + 8) | bit(s + 16), 0, 0, B(moveW(m, s, s + 16))}); for (u64 a = WPA[s + 8] & m.B; a;) { Way& e = eW.back(); const Key x = epB(m, s, pop(a)); e.g[e.n] = guard(x); e.ep[e.n++] = W(x); } } }
      else if (!q && !m.S) { Key n = without(m, s); n.q = true; n.S = 0; n.l = false; auto put = [&](u64 path) { if (const Table* t = find(n)) eN.push_back({s + 8, path, t->top.data()}); }; put(0); if (!m.l) for (u64 y = P.where(m.B) & ~men & ~bit(s + 8); y;) { const int p = pop(y); n.S = bit(p); put(bit(p)); } } }
    auto drop = [](vector<Way>& v) { v.erase(remove_if(v.begin(), v.end(), [](const Way& e) { return !e.table; }), v.end()); }; drop(eT); drop(eW);
    static thread_local vector<u64> outB, outW, hit, bs; outB.assign(4096, 0); outW.assign(4096, 0); T.w.assign(4096, 0); T.b.assign(4096, 0);
    if (q) { hit.resize(4096); for (int K = 0; K < 64; K++) for (int t = 0; t < 64; t++) hit[at(K, t)] = rays(men | bit(K), t); }
    const vector<u64>*goneW = nullptr, *goneB = nullptr; if (opt.GONE && q && m.W) if (const Table* t = find(gone(m))) if (!t->w.empty()) goneW = &t->w, goneB = &t->b; auto goneX = [&](int K) { return m.S ? __builtin_ctzll(m.S) : K; };
    auto H = [&](int K, int t) { return q ? hit[at(K, t)] : NA[t] & ~bit(K); };
    u64 rowsB[64] = {}, rowsW[64] = {};
    for (int K = 0; K < 64; K++) { if (has(men, K)) continue; for (int k = 0; k < 64; k++) { if (K == k || has(men, k) || has(KA[K], k)) continue; const int i = at(K, k); const u64 legal = m.l ? bit(K) : ~(men | bit(k));
      u64 w = 0; for (auto& e : eT) { if (has(KA[K], e.t)) w |= along((*e.table)[at(e.t, k)], K, e.t); if (has((*e.table)[i], e.t)) w |= hitsOf(q, e.occ | bit(k), K, e.t); }
      for (auto& e : eW) if (!has(e.path, K) && !has(e.path, k)) { u64 x = (*e.table)[i] & ~e.path; for (int j = 0; j < e.n; j++) x &= has(e.g[j], k) ? ALL : rd(e.ep[j], i) | (q ? 0 : hitsOf(q, 0, K, k)); w |= x; }
      { const u64 before = w & legal; for (auto& e : eN) if (e.t != K && e.t != k && !has(e.path, K) && !has(e.path, k) && (e.top[i] >> (e.t - 56) & 1)) { if (e.path && !(before & e.path)) USE[__builtin_ctzll(e.path)]++; w |= e.path ? e.path : bit(K); } }
      T.w[i] = outW[i] = (w & legal) | (goneW && has((*goneW)[i], goneX(K)) ? bit(K) : 0);
      if (has(c, K)) continue;
      if (known) { rowsB[K] |= bit(k); outB[i] = known->b[i]; continue; }
      u64 ok = legal; rowsB[K] |= bit(k); struct Late { u64 x; int t; }; static thread_local vector<Late> late; late.clear();
      for (auto& e : eK) if (has(KA[k], e.t) && !has(KA[K], e.t) && !has(e.check, e.t)) ok &= rd(e.table, at(K, e.t)) | hitsOf(q, e.occ, K, e.t);
      for (auto& e : eC) if (!has(e.check, k)) ok &= rd(e.table, i) | hitsOf(q, e.occ, K, k);
      if (!has(g, k)) {
        for (auto& e : eP) if (!has(e.path, K) && !has(e.path, k)) { u64 x = rd(e.table, i) | hitsOf(q, e.occ, K, k) | e.path; for (int j = 0; j < e.n; j++) x |= rd(e.ep[j], i); ok &= x; }
        for (auto& e : eX) { if (e.t == K || e.t == k) continue; bool fine; if (!e.path) fine = has(rd(e.table, i), K); else fine = has(KA[K], e.t) && !has(KA[k], e.t) && !has(e.check, e.t) && has(rd(e.table, at(e.t, k)), e.t); if (!fine) ok &= ~bit(e.t); }
        for (auto& e : eQ) { if (e.t == K || e.t == k) continue; u64 x = hitsOf(q, e.occ | bit(e.t), K, k) | bit(e.t); if (has(KA[K], e.t) && !has(KA[k], e.t) && !has(e.check, e.t)) x |= along(rd(e.table, at(e.t, k)), K, e.t); if (has(rd(e.table, i), e.t)) x |= hitsOf(q, e.occ | bit(k), K, e.t); if (opt.FIGHT && cnt(m.B) - 1 <= opt.LEFT) late.push_back({x, e.t}); else ok &= x; }
        if (ok) { u64 alive = H(K, k); for (u64 a = KA[k] & ~(men | g | KA[K]); a && ~alive;) { const int t = pop(a); if (t != K) alive |= ~((q ? LINES[t] : NA[t]) & ~bit(K)); }
          for (int t : steps) if (t != K && t != k) alive |= ~(bit(t) | ((q ? LINES[k] : NA[k]) & ~bit(K))); ok &= alive;
          for (auto& l : late) { u64 y = ok & ~l.x; if (y && opt.QUICK) { /* only where a check also aims at the new man, or where Black's king can hardly move */
              const u64 own = m.B & ~bit(l.t + 8), o = (men & ~bit(l.t + 8)) | bit(K) | bit(k) | bit(l.t); u64 e = KA[k] & ~(own | bit(l.t) | g | KA[K]);
              if (cnt(e) > opt.FEW && !(!q && (m.W & 0x00FF000000000000ull))) { u64 c, from = bit(K) & y; if (q) { c = attacksX(o, k, 0) & attacksX(o & ~bit(k), l.t, 0) & ~(m.W | m.S | bit(K)); for (u64 z = c; z;) from |= rays(o, pop(z)); } else { c = NA[k] & NA[l.t] & ~(m.W | bit(K)); from |= hop(c); }
                ok &= ~(y & ~from); y &= from; } }
            for (; y;) { const int X = pop(y); if (!fights(m, l.t, K, k, X)) ok &= ~bit(X); } } }
      }
      outB[i] = ok; } }
    if (rec) { rec->w.assign(262144, 255); rec->b.assign(262144, 255); for (int i = 0; i < 4096; i++) for (u64 a = T.w[i]; a;) rec->w[64 * i + pop(a)] = 0; }
    u64 todo[64]; for (int K = 0; K < 64; K++) todo[K] = rowsB[K];
    for (int round = 0; round < opt.LIMIT; round++) {
      static thread_local vector<u64> fresh; fresh.assign(4096, 0); u64 rows[64] = {}; bool any = false;
      for (int K = 0; K < 64; K++) for (u64 d = todo[K] & rowsB[K]; d;) { const int k = pop(d), i = at(K, k); u64 x = outB[i] & ~T.b[i]; if (!x) continue;
        for (u64 a = KA[k] & ~(men | g | KA[K]); a && x;) { const int t = pop(a); if (t == K) continue; u64 w = T.w[at(K, t)]; if (has(w, K)) w |= bit(t); x &= w | H(K, t); }
        if (x) { if (rec) for (u64 a = x; a;) rec->b[64 * i + pop(a)] = round; T.b[i] |= x; fresh[i] = x; rows[K] |= bit(k); any = true; } }
      if (!any) break;
      u64 ch[64] = {}; bool more = false;
      auto put = [&](int K, int k, u64 x) { const int i = at(K, k); x &= ~T.w[i]; if (x) { if (rec) for (u64 a = x; a;) rec->w[64 * i + pop(a)] = round + 1; T.w[i] |= x; ch[K] |= bit(k); more = true; } };
      for (int K = 0; K < 64; K++) for (u64 d = rows[K]; d;) { const int k = pop(d), i = at(K, k); const u64 x = fresh[i], legal = ~(men | bit(k)); const u64 y = x & ~bit(K);
        if (q) { u64 a = 0; const u64 o = men | bit(K) | bit(k); for (u64 z = y; z;) a |= rays(o, pop(z)); put(K, k, a & legal & ~bit(K)); } else put(K, k, hop(y) & legal & ~bit(K));
        for (u64 a = KA[K] & ~(men | bit(k) | KA[k]); a;) { const int t = pop(a); put(t, k, along(x, t, K) & legal); } }
      T.rounds = round + 1; if (!more) break;
      for (int K = 0; K < 64; K++) todo[K] = around(ch[K]);
    }
    if (goneB) for (int K = 0; K < 64; K++) for (u64 a = rowsB[K]; a;) { const int i = at(K, pop(a)); if (has((*goneB)[i], goneX(K))) T.b[i] |= bit(K); }
    if (q) { T.top.resize(4096); for (int i = 0; i < 4096; i++) T.top[i] = T.b[i] >> 56; }
  }
  /* everything, the knight on any square while there is a queen */
  void runAll(const vector<Key>& from, int threads) {
    auto t0 = chrono::steady_clock::now(); auto say = [&](const char* what) { fprintf(stderr, "%s %.0f s\n", what, chrono::duration<double>(chrono::steady_clock::now() - t0).count()); };
    const int most = P.queenMax; P.posts.clear(); P.guard = 0; enumerate(from); vector<Key> bases;
    for (auto& p : all) { const Key& m = p.first; if (m.q || m.l) continue; for (u64 x = m.W & 0x00FF000000000000ull; x;) { const int s = pop(x); if (has(occ(m), s + 8) || cnt(m.B) > most) continue; Key n = without(m, s); n.q = true; n.S = bit(s + 8); /* the knight can't be there */ bases.push_back(n); } }
    vector<Table*> q, rest; for (auto& p : all) (p.first.q ? q : rest).push_back(p.second.get());
    auto layers = [&](vector<Table*>& v, int threads, bool drop) { sort(v.begin(), v.end(), [](Table* a, Table* b) { return a->prog > b->prog; }); size_t old = 0; for (size_t i = 0; i < v.size();) { size_t j = i; while (j < v.size() && v[j]->prog == v[i]->prog) j++; atomic<size_t> next{i}; auto work = [&] { for (size_t k; (k = next++) < j;) solve(*v[k]); }; vector<thread> ts; for (int t = 1; t < threads; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join();
        if (drop) for (; old < i && v[old]->prog > v[i]->prog + 101; old++) if (v[old]->m.l) { vector<u64>().swap(v[old]->w); vector<u64>().swap(v[old]->b); }
        i = j; } };
    auto pick = [&](vector<Table*>& v, auto ok) { vector<Table*> r; for (Table* t : v) if (ok(t->m)) r.push_back(t); return r; }; auto pass = [&](vector<Table*> v, const char* what) { layers(v, threads, false); say(what); fprintf(stderr, "  %zu structures\n", v.size()); };
    vector<unique_ptr<Third>> subs(64); for (int n = 0; n < 64; n++) { auto T = make_unique<Third>(); T->P = P; T->opt = opt; T->keep = keep; T->base = this; subs[n] = std::move(T); }
    { atomic<int> next{0}; auto work = [&] { for (int n; (n = next++) < 64;) { vector<Key> f; for (Key b : bases) if (!has(b.W | b.B | b.S, n)) { b.S = bit(n); f.push_back(b); } subs[n]->enumerate(f); } }; vector<thread> ts; for (int t = 1; t < threads; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join(); }
    auto knights = [&](int pawns, const char* what) { /* queen and a knight that stands still */ atomic<int> next{0}; atomic<size_t> many{0}; auto work = [&] { for (int n; (n = next++) < 64;) { Third& T = *subs[n]; vector<Table*> v; for (auto& p : T.all) if (cnt(p.first.W) == pawns) v.push_back(p.second.get()); sort(v.begin(), v.end(), [](Table* a, Table* b) { return a->prog > b->prog; }); for (Table* t : v) T.solve(*t); many += v.size(); if (pawns) for (auto& p : T.all) { Table* t = p.second.get(); vector<u64>().swap(t->w); /* only b and top are asked for from now on */ if (!keep && cnt(t->m.B) > 2) vector<u64>().swap(t->b); } } };
      vector<thread> ts; for (int t = 1; t < threads; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join(); say(what); fprintf(stderr, "  %zu structures\n", many.load()); };
    pass(pick(q, [](const Key& m) { return !m.W; }), "queen");
    pass(pick(rest, [](const Key& m) { return m.l && cnt(m.W) == 1; }), "one pawn");
    pass(pick(q, [](const Key& m) { return cnt(m.W) == 1; }), "queen and pawn");
    knights(0, "queen and knight");
    sub = std::move(subs); for (int n = 0; n < 64; n++) P.posts.push_back(n);
    pass(pick(rest, [](const Key& m) { return !m.l && cnt(m.W) == 1; }), "knight and pawn");
    subs = std::move(sub); sub.clear(); { vector<int> none; none.swap(P.posts); knights(1, "queen, knight and pawn"); none.swap(P.posts); } sub = std::move(subs);
    pass(pick(rest, [](const Key& m) { return m.l && cnt(m.W) == 2; }), "two pawns");
    pass(pick(rest, [](const Key& m) { return !m.l && cnt(m.W) == 2; }), "knight and two pawns"); fprintf(stderr, "fights %ld of %ld\n", WON_.load(), TRIED.load());
  }
  void run(const vector<Key>& from, int threads) {
    enumerate(from); for (auto& m : from) if (Table* t = find(m)) t->asked = true; map<int, vector<Table*>, greater<int>> layers; for (auto& p : all) layers[p.second->prog].push_back(p.second.get());
    for (auto& l : layers) { atomic<size_t> next{0}; auto& v = l.second; auto work = [&] { for (size_t i; (i = next++) < v.size();) solve(*v[i]); }; vector<thread> ts; for (int t = 1; t < threads && (int)v.size() > t; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join(); if (after) for (Table* t : v) after(*t);
      /* what no later layer can lead to isn't needed any more */
      const int p = l.first, low = layers.rbegin()->first % 10000; const bool q = p >= 10000;
      auto drop = [&](Table* t) { if (!t->asked && !t->w.empty()) { vector<u64>().swap(t->w); vector<u64>().swap(t->b); } };
      for (auto& d : layers) { if ((d.first >= 10000) != q || d.first < p) continue; const int x = d.first; if (x > p + 101) for (Table* t : d.second) drop(t); }
      if (!q) for (auto& d : layers) { const int x = d.first; if (x < 10000 && x > p + 2 && x < low + 60) for (Table* t : d.second) drop(t); if (x >= 10000) for (Table* t : d.second) { drop(t); if (x - 10000 > p + 101) vector<uint8_t>().swap(t->top); } } }
  }
  size_t lone() const { size_t n = 0; for (auto& p : all) n += p.second->m.l; return n; }
  size_t queens() const { size_t n = 0; for (auto& p : all) n += p.second->m.q; return n; }
  int rounds() const { int r = 0; for (auto& p : all) r = max(r, p.second->rounds); return r; }
};
static u64 files(const string& s, int rank) { u64 b = 0; for (char c : s) b |= bit(8 * rank + c - 'a'); return b; }
static vector<string> trios() { vector<string> v; for (char a = 'a'; a < 'i'; a++) for (char b = a + 1; b < 'i'; b++) for (char c = b + 1; c < 'i'; c++) v.push_back({a, b, c}); return v; }
