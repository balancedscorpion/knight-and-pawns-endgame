/* duos.hpp: places where White has a knight on X and a new man on Y (0: queen, and what holds against her holds against a rook and a bishop; 3: a second knight).
   F: Black has a queen (0) or a knight (8) on q, or only pawns (16). Does Black hold? Exactly the rules of Solver/Tables.lean (blackQ, whiteQ, answerA, blackT, whiteT) for these places;
   the tables for one white man are those of ex.hpp. Only what is asked for is looked at, and what it leads to. */
#pragma once
#include "ex.hpp"
#include <set>
struct Duos { Ex& E; typedef tuple<int, int, u64, u64> DK; /* y, F, V, O */ struct Pos { int ki, K, k, X, Y, q; bool white; };
  vector<DK> keys; map<DK, int> ki; mutex mu; long limit = getenv("DUOMAX") ? atol(getenv("DUOMAX")) : 3000000; bool any = !getenv("CHECKS") /* all moves of Black's, not only checks */; long asked = 0, held = 0, gave = 0;
  int key(int y, int F, u64 V, u64 O) { auto [i, f] = ki.try_emplace(DK{y, F, V, O}, (int)keys.size()); if (f) keys.push_back(DK{y, F, V, O}); return i->second; }
  static u64 pack(const Pos& p) { return (u64)p.ki << 32 | (u64)p.K << 26 | p.k << 20 | p.X << 14 | p.Y << 8 | p.q << 1 | p.white; }
  static Pos open(u64 c) { return {(int)(c >> 32), (int)(c >> 26 & 63), (int)(c >> 20 & 63), (int)(c >> 14 & 63), (int)(c >> 8 & 63), (int)(c >> 1 & 63), (bool)(c & 1)}; }
  struct Node { u64 id; uint8_t st = 0; /* 0 not looked at, 1 holds as far as we know, 2 lost */ bool root = false, taken = false; int choice = -1; vector<int> kids, up; /* kids: the answers of Black (one is chosen), or all of White's moves */ int single = -1; /* index in `singles`: taken at once */ };
  struct Single { int x, F; u64 V, O; int K, k, X, bit_; }; vector<Single> singles; vector<Node> N; unordered_map<u64, int> at_;
  Duos(Ex& e) : E(e) {}
  int node(const Pos& p) { const u64 id = pack(p); auto [i, f] = at_.try_emplace(id, (int)N.size()); if (f) { N.emplace_back(); N.back().id = id; } return i->second; }
  /* ---- tables for one white man, White to move ---- */
  struct Ref { int kind = -1; u64 V, O; int i; WordsP w; Ex::AWP a; }; array<Ref, 1024> refs;
  Ref& ref(int kind, u64 V, u64 O) { size_t h = ((V * 0x9E3779B97F4A7C15ull) ^ (O * 0xD6E8FEB86659FD93ull)) >> 40; h = (h * 31 + kind) & 1023; Ref& r = refs[h]; if (r.kind == kind && r.V == V && r.O == O) return r; r.kind = kind; r.V = V; r.O = O; r.w = nullptr; r.a = nullptr; if (kind < 16) { auto z = E.ia.find(Key3{kind, V, O}); r.i = z == E.ia.end() ? -1 : z->second; if (r.i >= 0 && !E.A[r.i].c.empty()) r.a = E.av(r.i); } else { auto z = E.ib.find(QTs::Key{V, O, kind - 16}); r.i = z == E.ib.end() || !E.B[z->second].allowed ? -1 : z->second; if (r.i >= 0 && (kind & 7) != 4) r.w = E.half(r.i, true); } return r; }
  bool one(int x, int F, u64 V, u64 O, int K, int k, int X, int q) { /* Black's king isn't attacked by the other man */ if (has(sees(x, X, V | O | bit(K) | (F == 16 ? 0 : bit(q))), k) || has(pawnsW(V), k)) return false; if (F == 16) { const Ref& r = ref(x, V, O); return r.a && has(r.a->w[at(K, k)], X); } const Ref& r = ref(16 + (::cb(x) | F), V, O); return r.i >= 0 && has((*r.w)[t3(K, k, X)], q); }
  /* ---- the board ---- */
  static u64 sees(int y, int s, u64 occ) { return y == 3 ? NA[s] : qa(occ, s); }
  /* Black to move. Returns 1 if he has an answer that needs no place of this kind; else the places he can go to */
  int black(const Pos& p, vector<Pos>& to, Single& how) { const auto [y, F, V, O] = keys[p.ki]; const int K = p.K, k = p.k, X = p.X, Y = p.Y, q = p.q; const u64 S = V | O, two = bit(X) | bit(Y), kings = bit(K) | bit(k), occ = S | two | kings | (F == 16 ? 0 : bit(q)); how.x = -1; if (has(pawnsB(O), K)) return 1;
    auto took = [&](int x, u64 V1, u64 O1, int k1, int X1, int q1) { if (!one(x, F, V1, O1, K, k1, X1, q1)) return false; how = {x, F, V1, O1, K, k1, X1, F == 16 ? X1 : q1}; return true; };
    if (F == 16) return blackA(p, to, how);
    if (has(sees(F ? 3 : 0, q, occ), K)) return 1;
    for (u64 a = KA[k] & ~KA[K] & ~O & ~bit(K) & ~bit(q) & two; a;) { const int t = pop(a); if (took(t == X ? y : 3, V, O, t, t == X ? Y : X, q)) return 1; }
    const u64 see = sees(F ? 3 : 0, q, occ & ~bit(q)) & ~O & ~kings; for (u64 a = see & two; a;) { const int t = pop(a); if (took(t == X ? y : 3, V, O, k, t == X ? Y : X, t)) return 1; }
    for (u64 a = O; a;) { const int s = pop(a); const u64 R = O & ~bit(s); for (u64 c = BPA[s] & two; c;) { const int t = pop(c); if (t >= 8 && took(t == X ? y : 3, V, R | bit(t), k, t == X ? Y : X, q)) return 1; } }
    for (u64 a = see & ~two; a;) { const int t = pop(a); to.push_back({has(V, t) ? key(y, F, V & ~bit(t), O) : p.ki, K, k, X, Y, t, true}); }
    for (u64 a = KA[k] & ~KA[K] & ~O & ~bit(K) & ~bit(q) & ~two; a;) { const int t = pop(a); to.push_back({has(V, t) ? key(y, F, V & ~bit(t), O) : p.ki, K, t, X, Y, q, true}); }
    for (u64 a = O; a;) { const int s = pop(a), t = s - 8; const u64 R = O & ~bit(s); if (t >= 8 && !has(occ, t)) { to.push_back({key(y, F, V, R | bit(t)), K, k, X, Y, q, true}); if (s >= 48 && !has(occ, t - 8) && !has(pawnsW(V), t)) to.push_back({key(y, F, V, R | bit(t - 8)), K, k, X, Y, q, true}); } for (u64 c = BPA[s] & V; c;) { const int t = pop(c); if (t >= 8) to.push_back({key(y, F, V & ~bit(t), R | bit(t)), K, k, X, Y, q, true}); } }
    return 0; }
  /* Black has only pawns: an answer at once (answerA), or his king steps to an empty square (blackT) */
  int blackA(const Pos& p, vector<Pos>& to, Single& how) { const auto [y, F, V, O] = keys[p.ki]; const int K = p.K, k = p.k, X = p.X, Y = p.Y; const u64 two = bit(X) | bit(Y), kings = bit(K) | bit(k), occ = V | O | two | kings; auto took = [&](int x, u64 O1, int k1, int X1) { if (!one(x, 16, V, O1, K, k1, X1, 0)) return false; how = {x, 16, V, O1, K, k1, X1, X1}; return true; };
    if (has(KA[k] & ~KA[K], Y) && took(3, O, Y, X)) return 1; if (has(KA[k] & ~KA[K], X) && took(y, O, X, Y)) return 1;
    for (u64 a = O; a;) { const int s = pop(a); const u64 R = O & ~bit(s); if (!has(BPA[s], X)) continue; if (X >= 8) { if (took(y, R | bit(X), k, Y)) return 1; } else for (int G : {0, 8}) if (one(y, G, V, R, K, k, Y, X)) { how = {y, G, V, R, K, k, Y, X}; return 1; } }
    for (u64 a = O & 0xFF00; a;) { const int s = pop(a), v = s - 8; if (has(occ, v)) continue; for (int G : {0, 8}) if (G == 0 || cnt(V) + cnt(O) - 1 <= E.KN) to.push_back({key(y, G, V, O & ~bit(s)), K, k, X, Y, v, true}); }
    for (u64 a = KA[k] & ~KA[K] & ~occ; a;) to.push_back({p.ki, K, pop(a), X, Y, 0, true});
    return 0; }
  /* White to move. False: White has a move that Black has no answer to for sure. Else all places with Black to move that must hold */
  bool white(const Pos& p, vector<Pos>& to) { const auto [y, F, V, O] = keys[p.ki]; const int K = p.K, k = p.k, X = p.X, Y = p.Y, q = p.q; const u64 S = V | O, two = bit(X) | bit(Y), kings = bit(K) | bit(k), men = V | two, bq = F == 16 ? 0 : bit(q), occ = S | two | kings | bq;
    /* Black isn't in check */ if (has(NA[X], k) || has(pawnsW(V), k) || has(sees(y, Y, occ), k)) return false; if (F != 16 && q == k) return false;
    auto put = [&](u64 V1, u64 O1, int K1, int X1, int Y1) { Pos n{V1 == V && O1 == O ? p.ki : key(y, F, V1, O1), K1, k, X1, Y1, q, false}; const u64 occ1 = V1 | O1 | bit(K1) | bit(k) | bit(X1) | bit(Y1); if (has(pawnsB(O1), K1)) return; if (F != 16 && has(sees(F ? 3 : 0, q, occ1), K1)) return; to.push_back(n); };
    for (u64 a = KA[K] & ~KA[k] & ~men & ~bit(k); a;) { const int t = pop(a); if (bq == bit(t)) return false; put(V, O & ~bit(t), t, X, Y); }
    for (u64 a = NA[X] & ~men & ~kings; a;) { const int t = pop(a); if (bq == bit(t)) return false; put(V, O & ~bit(t), K, t, Y); } for (u64 a = sees(y, Y, occ) & ~men & ~kings; a;) { const int t = pop(a); if (bq == bit(t)) return false; put(V, O & ~bit(t), K, X, t); }
    for (u64 a = V; a;) { const int s = pop(a), t = s + 8; const u64 V1 = V & ~bit(s); if (WPA[s] & bq) return false; if (!has(occ, t)) { if (t >= 56) return false; put(V1 | bit(t), O, K, X, Y); if (s < 16 && !has(occ, t + 8)) put(V1 | bit(t + 8), O, K, X, Y); } for (u64 c = WPA[s] & O; c;) { const int u = pop(c); if (u >= 56) return false; put(V1 | bit(u), O & ~bit(u), K, X, Y); } }
    return true; }
  /* ---- the search ---- */
  vector<int> todo; void lost(int i) { vector<int> st{i}; while (!st.empty()) { const int n = st.back(); st.pop_back(); if (N[n].st == 2) continue; N[n].st = 2; vector<int> up; up.swap(N[n].up); vector<int>().swap(N[n].kids); for (int u : up) { if (N[u].st == 2) continue; if (N[u].id & 1) { st.push_back(u); continue; } if (N[u].choice >= 0 && N[u].kids[N[u].choice] == n && !next(u)) st.push_back(u); } } }
  /* Black's next answer that isn't lost */ bool next(int u) { for (N[u].choice++; N[u].choice < (int)N[u].kids.size(); N[u].choice++) { const int c = N[u].kids[N[u].choice]; if (N[c].st == 2) continue; N[c].up.push_back(u); if (!N[c].st) todo.push_back(c); return true; } return false; }
  bool wanted(int i) const { if (N[i].root) return true; for (int u : N[i].up) if (N[u].st == 1 && ((N[u].id & 1) || (N[u].choice >= 0 && N[u].kids[N[u].choice] == i))) return true; return false; }
  bool sayit = getenv("SAYDUO"); bool holds(const Pos& p) { if (!sayit) return holds1(p); const size_t n0 = N.size(); const long g0 = gave; auto t0 = chrono::steady_clock::now(); const bool r = holds1(p); const double t = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (N.size() - n0 > 20000 || t > 0.05) { const auto [y, F, V, O] = keys[p.ki]; fprintf(stderr, "duo y%d F%d V%llx O%llx K%d k%d X%d Y%d q%d %s: %s, %zu new, %.2f s\n", y, F, V, O, p.K, p.k, p.X, p.Y, p.q, p.white ? "white" : "black", gave > g0 ? "?" : r ? "holds" : "lost", N.size() - n0, t); } return r; }
  bool holds1(const Pos& p) { const int r = node(p); if (N[r].st == 2) return false; if (N[r].st == 1) return true; asked++; const size_t before = N.size(); N[r].root = true; todo.assign(1, r); vector<Pos> to; bool out = false;
    while (!todo.empty() && N[r].st != 2) { const int i = todo.back(); todo.pop_back(); if (N[i].st || !wanted(i)) continue; if ((long)(N.size() - before) > limit) { out = true; break; } const Pos q = open(N[i].id); to.clear();
      if (q.white) { if (!white(q, to)) { lost(i); continue; } N[i].st = 1; vector<int> kids; for (auto& t : to) kids.push_back(node(t)); bool bad = false; for (int c : kids) if (N[c].st == 2) bad = true; if (bad) { lost(i); continue; } N[i].kids = kids; for (int c : kids) { N[c].up.push_back(i); if (!N[c].st) todo.push_back(c); } }
      else { Single how; if (black(q, to, how)) { N[i].st = 1; N[i].choice = -1; if (how.x >= 0) { N[i].single = singles.size(); singles.push_back(how); } continue; }
        /* first the answers after which White has few moves */ vector<array<int, 3>> o; vector<Pos> w; for (auto& t : to) { w.clear(); const int c = node(t); if (N[c].st == 2) continue; if (N[c].st == 1) { o.push_back({-1, c, 0}); continue; } if (!white(t, w)) { lost(c); continue; } if (!any && w.size() > 9) continue; o.push_back({(int)w.size(), c, 0}); } sort(o.begin(), o.end()); N[i].st = 1; N[i].choice = -1; N[i].kids.clear(); for (auto& e : o) N[i].kids.push_back(e[1]); if (!next(i)) lost(i); } }
    N[r].root = false; if (out) { gave++; /* not decided: what was assumed on the way isn't certain */ forget(); return false; } if (N[r].st == 1) held++; return N[r].st == 1; }
  /* after giving up: keep only what is certain */ void forget() { for (auto& n : N) if (n.st == 1 && !n.taken) { n.st = 0; n.choice = -1; n.kids.clear(); n.up.clear(); n.single = -1; } todo.clear(); }
  /* everything that a place that holds is built on */ template <class F, class G> void take(const Pos& p, F place, G single) { vector<int> st{node(p)}; while (!st.empty()) { const int i = st.back(); st.pop_back(); Node& n = N[i]; if (n.taken) continue; n.taken = true; if (n.st != 1) { fprintf(stderr, "a place that isn't certain\n"); exit(1); } place(open(n.id)); if (n.single >= 0) single(singles[n.single]); if (n.id & 1) for (int c : n.kids) st.push_back(c); else if (n.choice >= 0) st.push_back(n.kids[n.choice]); } } };
