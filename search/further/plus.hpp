/* What is certain about a placement of these pieces, for all squares of the kings and the knight at once?
     White: king, knight (or not), up to two pawns      Black: king, up to three pawns
   One pawn structure at a time, later structures first. For each pair of king squares a 64-bit word holds the knight's squares.
     ww, wl: White to move and White wins, loses      bl, bw: Black to move and White wins, Black wins
   A new queen that can't be taken at once isn't followed any further. Four questions, and what such a queen counts as:
     WON       is White sure to win?       White's queen wins if Black has no pawn left and isn't stalemated. Black's queen wins.
     LOST      is White sure to lose?      Black's queen wins if White has only his king and isn't stalemated. White's queen wins.
     NOT_LOST  is White sure not to lose?  Black's queen wins. White's queen loses, unless Black has no pawn left.
     NOT_WON   is Black sure not to lose?  White's queen wins. Black's queen loses, unless White has only his king.
   For the last two, look at what is NOT marked as lost or won. */
#pragma once
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
typedef uint64_t u64;
enum { WON, LOST, NOT_LOST, NOT_WON };
static inline u64 bit(int s) { return 1ull << s; }
static inline bool has(u64 b, int s) { return b >> s & 1; }
static inline int pop(u64& b) {
  int s = __builtin_ctzll(b);
  b &= b - 1;
  return s;
}
static inline int cnt(u64 b) { return __builtin_popcountll(b); }
static u64 KA[64], NA[64], WPA[64], BPA[64];
static void init() {
  for (int s = 0; s < 64; s++) {
    int r = s / 8, c = s % 8;
    auto put = [&](u64& b, int y, int x) {
      if (y >= 0 && y < 8 && x >= 0 && x < 8) b |= bit(y * 8 + x);
    };
    for (int y = -1; y <= 1; y++)
      for (int x = -1; x <= 1; x++)
        if (x || y) put(KA[s], r + y, c + x);
    for (int y : {-2, -1, 1, 2})
      for (int x : {-2, -1, 1, 2})
        if (abs(x) != abs(y)) put(NA[s], r + y, c + x);
    put(WPA[s], r + 1, c - 1);
    put(WPA[s], r + 1, c + 1);
    put(BPA[s], r - 1, c - 1);
    put(BPA[s], r - 1, c + 1);
  }
}
static u64 pawnsW(u64 W) {
  u64 a = 0;
  while (W) a |= WPA[pop(W)];
  return a;
}
static u64 pawnsB(u64 B) {
  u64 a = 0;
  while (B) a |= BPA[pop(B)];
  return a;
}
static u64 queenA(int s, u64 occ) {
  u64 a = 0;
  int r = s / 8, c = s % 8;
  for (int y = -1; y <= 1; y++)
    for (int x = -1; x <= 1; x++)
      if (x || y)
        for (int i = r + y, j = c + x; i >= 0 && i < 8 && j >= 0 && j < 8; i += y, j += x) {
          a |= bit(i * 8 + j);
          if (has(occ, i * 8 + j)) break;
        }
  return a;
}
/* White has only his king left and Black has just made a queen: is it stalemate? */
static bool stuck(u64 C, int wk, int bk, int q) {
  const u64 occ = C | bit(bk) | bit(q), hit = queenA(q, occ | bit(wk)) | KA[bk] | pawnsB(C);
  return !has(hit, wk) && !(KA[wk] & ~(queenA(q, occ) | KA[bk] | pawnsB(C)));
}
/* exact tables for the endings with queens, if there are any (see queens.hpp): can White win? */
static function<u64(u64 W, int kind, int K, int k, int q)> NEWB; /* White to move, Black has just made a queen on q */
static function<u64(u64 W, u64 C, int kind, int K, int k, int q)> NEWB2; /* the same, C are Black's other pawns */
static function<bool(u64 V, u64 B, int K, int k, int Q)> NEWW; /* Black to move, White has just made a queen on Q, has pawns V and no knight */
static function<u64(u64 V, u64 B, int K, int k, int Q, u64 win)> NEWN; /* Black to move, White has just made a queen on Q, has pawns V and a knight: of the knight's squares in win, those where White really wins */
static int HOPE = getenv("HOPE") ? atoi(getenv("HOPE")) : 0; /* 1: always, r: only if White has no pawn on rank r or beyond */
static bool answered(u64 W, u64 C, int wk, int bk, int q, bool knight) { /* 302: only if he still has the knight or another pawn */ /* can White make a queen at once, and keep her? */
  const u64 occ = W | C | bit(wk) | bit(bk) | bit(q); if (has(queenA(q, occ), wk)) return false; /* he is in check */
  for (u64 w = W & 0x00FF000000000000ull; w;) { const int p = pop(w), t = p + 8; if (has(occ, t)) continue; if (HOPE == 301 && !(W & ~bit(p))) continue; if (HOPE == 302 && !(W & ~bit(p)) && !knight) continue; if (HOPE == 303 && !knight) continue; const u64 o = occ & ~bit(p); if (has(queenA(q, o), t)) continue; if (has(KA[bk], t) && !has(KA[wk] | pawnsW(W & ~bit(p)), t)) continue; return true; }
  return false; }
static inline u64 hop(u64 b) {
  const u64 a = 0xFEFEFEFEFEFEFEFEull, h = 0x7F7F7F7F7F7F7F7Full, ab = 0xFCFCFCFCFCFCFCFCull, gh = 0x3F3F3F3F3F3F3F3Full;
  return (b << 17 & a) | (b << 15 & h) | (b << 10 & ab) | (b << 6 & gh) | (b >> 17 & h) | (b >> 15 & a) | (b >> 10 & gh) | (b >> 6 & ab);
}
static bool hopeful(u64 W) { return HOPE == 1 || HOPE >= 300 || (HOPE > 1 && !(W >> (8 * (HOPE - 1)))); }
static bool EXACT = false; /* NEWB2 says exactly where White wins, his captures included */ static bool EPW = false; /* Black's half in the strict way: he never takes in passing and never lets White do it */ static bool NOEP = false; static bool OLDHOPE = false; /* a new black queen that can't be taken at once holds */
static int HOPE2 = getenv("HOPE2") ? atoi(getenv("HOPE2")) : 0;
static bool LAZY = true;
struct Lazy { vector<u64> v; u64 operator[](int i) const { return v.empty() ? 0 : v[i]; } u64& operator[](int i) { static thread_local u64 none; none = 0; return v.empty() ? none : v[i]; } Lazy& operator=(const vector<u64>& o) { if (!LAZY) v = o; return *this; } };
struct Slice {
  u64 W, B;
  bool N;
  int prog;
  vector<u64> ww, bl; Lazy wl, bw;
};
static inline int at(int wk, int bk) { return wk << 6 | bk; }
template <class V> static inline bool lone(const V& v, int wk, int bk) {
  return has(v[wk], bk);
} /* structures without a knight: 64 words, one row of Black's king squares each */
static inline u64 around(u64 b) {
  const u64 a = 0xFEFEFEFEFEFEFEFEull, h = 0x7F7F7F7F7F7F7F7Full;
  const u64 r = b | (b << 1 & a) | (b >> 1 & h);
  return (r << 8) | (r >> 8) | (b << 1 & a) | (b >> 1 & h);
}
static u64 key(u64 W, u64 B, bool N) {
  u64 k = N;
  int i = 0;
  for (; W; i++) k = k * 65 + pop(W) + 1;
  for (; i < 2; i++) k *= 65;
  for (i = 0; B; i++) k = k * 65 + pop(B) + 1;
  for (; i < 3; i++) k *= 65;
  return k;
}
struct Solver {
  int mode; int waitFrom = 9; /* White's pawns wait while Black has that many pawns */
  bool wait(u64 B) const { return cnt(B) >= waitFrom; }
  unordered_map<u64, unique_ptr<Slice>> all;
  bool winsOnly = false; /* only White's wins are needed (WON, NOT_WON) */
  Slice* find(u64 W, u64 B, bool N) const {
    auto i = all.find(key(W, B, N));
    return i == all.end() ? nullptr : i->second.get();
  }
  static int progress(u64 W, u64 B, bool N) {
    int p = N ? 0 : 1;
    p += 100 * (5 - cnt(W) - cnt(B));
    while (W) p += pop(W) / 8;
    while (B) p += 7 - pop(B) / 8;
    return p;
  }
  /* which knight squares make the position a legal one (without a knight: bit 0) */
  static u64 legalW(const Slice& S, u64 wpa, int wk, int bk) {
    const u64 P = S.W | S.B;
    if (wk == bk || has(P, wk) || has(P, bk) || has(KA[wk], bk) || has(wpa, bk)) return 0;
    return S.N ? ~(P | bit(wk) | bit(bk) | NA[bk]) : 1;
  }
  static u64 legalB(const Slice& S, u64 bpa, int wk, int bk) {
    const u64 P = S.W | S.B;
    if (wk == bk || has(P, wk) || has(P, bk) || has(KA[wk], bk) || has(bpa, wk)) return 0;
    return S.N ? ~(P | bit(wk) | bit(bk)) : 1;
  }
  struct Step {
    Slice* s;
    int mid, to;
    vector<Slice*> ep;
  };
  void enumerate(u64 W0, u64 B0, bool N0) {
    vector<Slice*> todo;
    auto add = [&](u64 W, u64 B, bool N) {
      auto& p = all[key(W, B, N)];
      if (p) return;
      p.reset(new Slice{W, B, N, progress(W, B, N), {}, {}, {}, {}}); 
      todo.push_back(p.get());
    };
    add(W0, B0, N0);
    while (!todo.empty()) {
      const Slice s = {todo.back()->W, todo.back()->B, todo.back()->N, 0, {}, {}, {}, {}};
      todo.pop_back();
      const u64 W = s.W, B = s.B, occ = W | B;
      const bool N = s.N;
      if (N) add(W, B, false);
      for (u64 t = W; t;) {
        int w = pop(t);
        add(W & ~bit(w), B, N);
        for (u64 a = WPA[w] & B; a;) {
          int x = pop(a);
          add((W & ~bit(w)) | bit(x), B & ~bit(x), N);
        }
        if (!wait(B) && w < 48 && !has(occ, w + 8)) {
          add((W & ~bit(w)) | bit(w + 8), B, N);
          if (w < 16 && !has(occ, w + 16)) {
            add((W & ~bit(w)) | bit(w + 16), B, N);
            for (u64 a = WPA[w] << 8 >> 8; a;) {
              int m = pop(a), e = m + 8;
              if (has(B, e)) add(W & ~bit(w), (B & ~bit(e)) | bit(w + 8), N);
            }
          }
        }
      }
      for (u64 t = B; t;) {
        int b = pop(t);
        add(W, B & ~bit(b), N);
        for (u64 a = BPA[b] & W; a;) {
          int x = pop(a);
          add(W & ~bit(x), (B & ~bit(b)) | bit(x), N);
        }
        if (N && b >= 16)
          for (u64 a = BPA[b] & ~occ; a;) add(W, (B & ~bit(b)) | bit(pop(a)), false);
        if (b >= 16 && !has(occ, b - 8)) {
          add(W, (B & ~bit(b)) | bit(b - 8), N);
          if (b >= 48 && !has(occ, b - 16)) {
            add(W, (B & ~bit(b)) | bit(b - 16), N);
            for (int d : {-1, 1}) {
              int e = b - 16 + d;
              if (e / 8 == 4 && has(W, e)) add((W & ~bit(e)) | bit(b - 8), B & ~bit(b), N);
            }
          }
        }
      }
    }
  }
  void solve(Slice& S) {
    if (!S.N) return solveLone(S);
    const u64 W = S.W, B = S.B, P = W | B, wpa = pawnsW(W), bpa = pawnsB(B);
    const bool N = S.N;
    const u64 FULL = N ? ~0ull : 1;
    S.ww.assign(4096, 0);
    S.bl = S.ww; S.bw = S.ww; S.wl = S.ww;
    if (!W && !B) return;
    static thread_local vector<u64> lw, lb, eww, ewn, ewa, ebb, ebn, eba;
    for (auto* v : {&lw, &lb, &eww, &ewn, &ewa, &ebb, &ebn, &eba}) v->assign(4096, 0);
    vector<int> pairs;
    for (int wk = 0; wk < 64; wk++)
      for (int bk = 0; bk < 64; bk++) {
        const int i = at(wk, bk);
        lw[i] = legalW(S, wpa, wk, bk);
        lb[i] = legalB(S, bpa, wk, bk);
        if (lw[i] | lb[i]) pairs.push_back(i);
      }
    /* moves out of this structure. eww: White can win that way; ewn: White has a way that doesn't lose; ewa: any way at all. The same for Black: ebb, ebn, eba */
    auto forW = [&](int i, u64 m, u64 legal, u64 win, u64 loss) {
      m &= legal;
      ewa[i] |= m;
      eww[i] |= m & win;
      ewn[i] |= m & ~loss;
    };
    auto forB = [&](int i, u64 m, u64 legal, u64 win, u64 loss) {
      m &= legal;
      eba[i] |= m;
      ebb[i] |= m & win;
      ebn[i] |= m & ~loss;
    };
    for (u64 x = B; x;) {
      int s = pop(x);
      const Slice* t = find(W, B & ~bit(s), N);
      const u64 tb = pawnsB(t->B);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        if (N && has(legalB(*t, tb, wk, bk), s)) {
          const u64 b = bit(s);
          forW(i, NA[s], ~0ull, t->bl[i] & b ? ~0ull : 0, t->bw[i] & b ? ~0ull : 0);
        }
        if (has(KA[wk], s)) {
          const int j = at(s, bk);
          forW(i, FULL, legalB(*t, tb, s, bk), t->bl[j], t->bw[j]);
        }
      }
    }
    for (u64 x = W; x;) {
      int s = pop(x);
      const Slice* t = find(W & ~bit(s), B, N);
      const u64 ta = pawnsW(t->W);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        if (has(KA[bk], s)) {
          const int j = at(wk, s);
          forB(i, FULL, legalW(*t, ta, wk, s), t->wl[j], t->ww[j]);
        }
      }
    }
    struct Out {
      const Slice* t;
      int mid, to;
      vector<const Slice*> ep;
    };
    vector<Out> wo, bo;
    for (u64 x = W; x;) {
      int w = pop(x);
      for (u64 a = WPA[w] & B; a;) {
        int s = pop(a);
        wo.push_back({find((W & ~bit(w)) | bit(s), B & ~bit(s), N), -1, -1, {}});
      }
      if (wait(B) || w >= 48 || has(P, w + 8)) continue;
      wo.push_back({find((W & ~bit(w)) | bit(w + 8), B, N), -1, w + 8, {}});
      if (w < 16 && !has(P, w + 16)) {
        Out o{find((W & ~bit(w)) | bit(w + 16), B, N), w + 8, w + 16, {}};
        for (int d : {-1, 1}) {
          int e = w + 16 + d;
          if (!EPW && e / 8 == 3 && has(B, e)) o.ep.push_back(find(W & ~bit(w), (B & ~bit(e)) | bit(w + 8), N));
        }
        if (NOEP && !o.ep.empty()) continue;
        wo.push_back(o);
      }
    }
    for (auto& o : wo) {
      const u64 tb = pawnsB(o.t->B);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        if (o.to >= 0 && (wk == o.to || bk == o.to || wk == o.mid || bk == o.mid)) continue;
        u64 m = FULL;
        if (N && o.mid >= 0) m &= ~bit(o.mid);
        u64 legal = legalB(*o.t, tb, wk, bk), win = o.t->bl[i], loss = o.t->bw[i];
        for (auto* e : o.ep) {
          const u64 l = legalW(*e, pawnsW(e->W), wk, bk);
          win &= ~l | e->ww[i];
          loss |= l & e->wl[i];
        }
        forW(i, m, legal, win, loss);
      }
    }
    for (u64 x = B; x;) {
      int b = pop(x);
      for (u64 a = BPA[b] & W; a;) {
        int s = pop(a);
        bo.push_back({find(W & ~bit(s), (B & ~bit(b)) | bit(s), N), -1, -1, {}});
      }
      if (b < 16 || has(P, b - 8)) continue;
      bo.push_back({find(W, (B & ~bit(b)) | bit(b - 8), N), -1, b - 8, {}});
      if (b >= 48 && !has(P, b - 16)) {
        Out o{find(W, (B & ~bit(b)) | bit(b - 16), N), b - 8, b - 16, {}};
        for (int d : {-1, 1}) {
          int e = b - 16 + d;
          if (!NOEP && e / 8 == 4 && has(W, e)) o.ep.push_back(find((W & ~bit(e)) | bit(b - 8), B & ~bit(b), N));
        }
        if (EPW && !o.ep.empty()) continue;
        bo.push_back(o);
      }
    }
    for (auto& o : bo) {
      const u64 ta = pawnsW(o.t->W);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        if (o.to >= 0 && (wk == o.to || bk == o.to || wk == o.mid || bk == o.mid)) continue;
        u64 m = FULL;
        if (N && o.mid >= 0) m &= ~bit(o.mid);
        u64 legal = legalW(*o.t, ta, wk, bk), win = o.t->wl[i], loss = o.t->ww[i];
        for (auto* e : o.ep) {
          const u64 l = legalB(*e, pawnsB(e->B), wk, bk);
          win &= ~l | e->bw[i];
          loss |= l & e->bl[i];
        }
        forB(i, m, legal, win, loss);
      }
    }
    /* the knight is taken: by the king, by a pawn */
    if (N) {
      const Slice* t = find(W, B, false);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        for (u64 a = KA[bk] & ~P; a;) {
          int s = pop(a);
          if (s == wk) continue;
          if (legalW(*t, wpa, wk, s)) forB(i, bit(s), ~0ull, lone(t->wl, wk, s) ? ~0ull : 0, lone(t->ww, wk, s) ? ~0ull : 0);
        }
      }
      for (u64 x = B; x;) {
        int b = pop(x);
        if (b < 16) continue;
        for (u64 a = BPA[b] & ~P; a;) {
          int s = pop(a);
          const Slice* u = find(W, (B & ~bit(b)) | bit(s), false);
          for (int i : pairs) {
            const int wk = i >> 6, bk = i & 63;
            if (wk == s || bk == s) continue;
            if (legalW(*u, wpa, wk, bk)) forB(i, bit(s), ~0ull, lone(u->wl, wk, bk) ? ~0ull : 0, lone(u->ww, wk, bk) ? ~0ull : 0);
          }
        }
      }
    }
    /* new queens, all squares of the knight at once */
    for (u64 x = W & 0xFF000000000000ull; x;) {
      const int w = pop(x), q = w + 8;
      const u64 V = W & ~bit(w), vpa = pawnsW(V);
      const Slice* t = find(V, B, N);
      for (int i : pairs) {
        const int wk = i >> 6, bk = i & 63;
        if (wk == q || bk == q || !lw[i] || has(bpa, wk)) continue;
        const u64 legal = N ? lw[i] & ~bit(q) : 1, occ = V | B | bit(wk) | bit(q);
        u64 win = legal, loss = 0;
        const bool near = has(KA[bk], q) && !has(KA[wk] | vpa, q);
        if (near) {
          const u64 open = N ? legal & ~NA[q] : 1;
          const int k = at(wk, q);
          win &= ~open | t->ww[k];
          loss = open & t->wl[k];
        }
        if (mode == NOT_LOST) win = 0, loss = B ? legal : 0;
        if (mode == WON && B) win = 0;
        if (mode == NOT_WON && NEWN) win = NEWN(V, B, wk, bk, q, win);
        /* HOPE2: White's new queen doesn't win if Black has a pawn on his seventh rank. 1: any, 2: one that can step to its last rank at once, 3: only a rook's or bishop's pawn */
        if (mode == NOT_WON && HOPE2 && HOPE2 < 4) { u64 p = B & 0xFF00ull; if (HOPE2 == 2) p &= ~(occ << 8); if (HOPE2 == 3) p &= 0xA500ull; if (p) win = 0; }
        if (mode == WON && !near && !has(queenA(q, occ | bit(bk)), bk)) { /* stalemate? */
          const u64 to = KA[bk] & ~queenA(q, occ) & ~KA[wk] & ~vpa;
          if (!N && !to) win = 0;
          if (N)
            for (u64 a = win; a;) {
              const int n = pop(a);
              if (!(to & ~NA[n])) win &= ~bit(n);
            }
        }
        forW(i, legal, ~0ull, win, loss);
      }
    }
    for (u64 x = B & 0xFF00ull; x;) {
      const int b = pop(x);
      const u64 C = B & ~bit(b), cpa = pawnsB(C);
      for (int way = 0; way < (N ? 3 : 1); way++) {
        const int q = way ? b - 8 + (way == 1 ? -1 : 1) : b - 8;
        if (way && !has(BPA[b], q)) continue;
        const bool M = N && !way;
        const Slice* t = find(W, C, M);
        for (int i : pairs) {
          const int wk = i >> 6, bk = i & 63;
          if (!lb[i] || wk == q || bk == q || has(wpa, bk)) continue;
          const u64 legal = way ? lb[i] & bit(q) : N ? lb[i] & ~NA[bk] & ~bit(q) : 1;
          if (!legal) continue;
          const u64 occ = W | C | bit(bk) | bit(q), guard = KA[bk] | cpa;
          u64 win = 0, safe = 0; /* for White: wins; doesn't lose */
          if (has(KA[wk], q) && !has(guard, q)) {
            const int k = at(q, bk);
            const u64 l = M ? legal : 1, a = M ? l & t->bl[k] : lone(t->bl, q, bk), s = M ? l & ~t->bw[k] : !lone(t->bw, q, bk);
            win |= way ? (a ? legal : 0) : a;
            safe |= way ? (s ? legal : 0) : s;
          }
          if (M && !has(guard, wk)) {
            const u64 a = legal & NA[q];
            if (a) {
              if (has(t->bl[i], q)) win |= a;
              if (!has(t->bw[i], q)) safe |= a;
            }
          }
          if (mode == NOT_WON) {
            if (EXACT) { forB(i, legal, ~0ull, 0, W || M ? NEWB2(W, C, M, wk, bk, q) : 0); continue; } if (NEWB || NEWB2) { const u64 taken = (has(KA[wk], q) && !has(guard, q) ? ~0ull : 0) | (M ? NA[q] : 0); forB(i, legal, ~0ull, 0, win | (W || M ? (NEWB2 ? NEWB2(W, C, M, wk, bk, q) : NEWB(W, M, wk, bk, q)) & (M ? ~taken : taken ? 0 : ~0ull) : 0)); continue; }
            forB(i, legal, ~0ull, 0, hopeful(W) ? win | (HOPE >= 300 && answered(W, C, wk, bk, q, M) ? legal : 0) : W || M ? legal : 0);
            continue;
          }
          if (mode == LOST && (W || M || stuck(C, wk, bk, q))) safe = legal;
          forB(i, legal, ~0ull, legal & ~safe, win);
        }
      }
    }
    /* inside the structure, until nothing changes. db, dw: pairs of king squares to look at again (Black to move, by White's king; White to move, by Black's king) */
    u64 db[64], dw[64];
    memset(db, 255, sizeof db);
    memset(dw, 255, sizeof dw);
    u64 KW[64];
    for (int k = 0; k < 64; k++) KW[k] = KA[k] & ~P;
    for (bool more = true; more;) {
      more = false;
      for (int wk = 0; wk < 64; wk++)
        for (u64 d = exchange(db[wk], 0); d;) {
          const int bk = pop(d), i = at(wk, bk);
          if (!lb[i]) continue;
          more = true;
          u64 esc = ebn[i], any = eba[i], win = ebb[i];
          const u64 chk = has(wpa, bk) ? ~0ull : N ? NA[bk] : 0;
          for (u64 a = KW[bk]; a;) {
            int k = pop(a), j = at(wk, k);
            u64 l = lw[j];
            if (N) l &= ~bit(k);
            any |= l;
            esc |= l & ~S.ww[j];
            win |= S.wl[j];
          }
          if (winsOnly) win = 0;
          const u64 bl = lb[i] & ~esc & (any | chk), bw = lb[i] & win;
          if ((bl & ~S.bl[i]) | (bw & ~S.bw[i])) {
            S.bl[i] |= bl;
            S.bw[i] |= bw;
            if (N) dw[bk] |= bit(wk);
            for (u64 a = KW[wk]; a;) dw[bk] |= bit(pop(a));
          }
        }
      for (int bk = 0; bk < 64; bk++)
        for (u64 d = exchange(dw[bk], 0); d;) {
          const int wk = pop(d), i = at(wk, bk);
          if (!lw[i]) continue;
          more = true;
          u64 win = eww[i], esc = ewn[i], any = ewa[i];
          const u64 chk = has(bpa, wk) ? ~0ull : 0;
          if (winsOnly) {
            if (N) win |= hop(S.bl[i]);
            for (u64 a = KW[wk]; a;) win |= S.bl[at(pop(a), bk)];
            const u64 ww = lw[i] & win;
            if (ww & ~S.ww[i]) {
              S.ww[i] |= ww;
              for (u64 a = KW[bk]; a;) db[wk] |= bit(pop(a));
            }
            continue;
          }
          if (N) {
            win |= hop(S.bl[i]);
            esc |= hop(lb[i] & ~S.bw[i]);
            any |= hop(lb[i]);
          }
          for (u64 a = KW[wk]; a;) {
            int k = pop(a), j = at(k, bk);
            u64 l = lb[j];
            if (N) l &= ~bit(k);
            any |= l;
            esc |= l & ~S.bw[j];
            win |= S.bl[j];
          }
          const u64 ww = lw[i] & win, wl = lw[i] & ~esc & (any | chk);
          if ((ww & ~S.ww[i]) | (wl & ~S.wl[i])) {
            S.ww[i] |= ww;
            S.wl[i] |= wl;
            for (u64 a = KW[bk]; a;) db[wk] |= bit(pop(a));
          }
        }
    }
  }
  /* the same without the knight, a whole row of Black's king squares at once */
  void solveLone(Slice& S) {
    const u64 W = S.W, B = S.B, P = W | B, wpa = pawnsW(W), bpa = pawnsB(B);
    S.ww.assign(64, 0);
    S.bl = S.ww; S.bw = S.ww; S.wl = S.ww;
    if (!W && !B) return;
    u64 lw[64], lb[64], eww[64] = {}, ewn[64] = {}, ewa[64] = {}, ebb[64] = {}, ebn[64] = {}, eba[64] = {};
    auto rowW = [](u64 W, u64 B, int wk) {
      const u64 P = W | B;
      return has(P, wk) ? 0 : ~(P | bit(wk) | KA[wk] | pawnsW(W));
    };
    auto rowB = [](u64 W, u64 B, int wk) {
      const u64 P = W | B;
      return has(P, wk) || has(pawnsB(B), wk) ? 0 : ~(P | bit(wk) | KA[wk]);
    };
    for (int k = 0; k < 64; k++) {
      lw[k] = rowW(W, B, k);
      lb[k] = rowB(W, B, k);
    }
    auto forW = [&](int k, u64 m, u64 legal, u64 win, u64 loss) {
      m &= legal;
      ewa[k] |= m;
      eww[k] |= m & win;
      ewn[k] |= m & ~loss;
    };
    auto forB = [&](int k, u64 m, u64 legal, u64 win, u64 loss) {
      m &= legal;
      eba[k] |= m;
      ebb[k] |= m & win;
      ebn[k] |= m & ~loss;
    };
    for (u64 x = B; x;) {
      int s = pop(x);
      const Slice* t = find(W, B & ~bit(s), false);
      const u64 l = rowB(t->W, t->B, s);
      for (u64 a = KA[s] & ~P; a;) forW(pop(a), ~0ull, l, t->bl[s], t->bw[s]);
    }
    for (u64 x = W; x;) {
      int s = pop(x);
      const Slice* t = find(W & ~bit(s), B, false);
      for (int k = 0; k < 64; k++)
        if (has(rowW(t->W, t->B, k), s)) forB(k, KA[s], ~0ull, lone(t->wl, k, s) ? ~0ull : 0, lone(t->ww, k, s) ? ~0ull : 0);
    }
    auto out = [&](bool white, const Slice* t, int mid, int to, vector<const Slice*> ep) {
      const u64 m = ~((mid < 0 ? 0 : bit(mid)) | (to < 0 ? 0 : bit(to)));
      for (int k = 0; k < 64; k++) {
        if (!has(m, k) || has(P, k)) continue;
        u64 win = white ? t->bl[k] : t->wl[k], loss = white ? t->bw[k] : t->ww[k];
        for (auto* e : ep) {
          const u64 l = white ? rowW(e->W, e->B, k) : rowB(e->W, e->B, k);
          win &= ~l | (white ? e->ww[k] : e->bw[k]);
          loss |= l & (white ? e->wl[k] : e->bl[k]);
        }
        if (white)
          forW(k, m, rowB(t->W, t->B, k), win, loss);
        else
          forB(k, m, rowW(t->W, t->B, k), win, loss);
      }
    };
    for (u64 x = W; x;) {
      int w = pop(x);
      for (u64 a = WPA[w] & B; a;) {
        int s = pop(a);
        out(true, find((W & ~bit(w)) | bit(s), B & ~bit(s), false), -1, -1, {});
      }
      if (wait(B) || w >= 48 || has(P, w + 8)) continue;
      out(true, find((W & ~bit(w)) | bit(w + 8), B, false), -1, w + 8, {});
      if (w < 16 && !has(P, w + 16)) {
        vector<const Slice*> ep;
        for (int d : {-1, 1}) {
          int e = w + 16 + d;
          if (!EPW && e / 8 == 3 && has(B, e)) ep.push_back(find(W & ~bit(w), (B & ~bit(e)) | bit(w + 8), false));
        }
        if (NOEP && !ep.empty()) continue;
        out(true, find((W & ~bit(w)) | bit(w + 16), B, false), w + 8, w + 16, ep);
      }
    }
    for (u64 x = B; x;) {
      int b = pop(x);
      for (u64 a = BPA[b] & W; a;) {
        int s = pop(a);
        out(false, find(W & ~bit(s), (B & ~bit(b)) | bit(s), false), -1, -1, {});
      }
      if (b < 16 || has(P, b - 8)) continue;
      out(false, find(W, (B & ~bit(b)) | bit(b - 8), false), -1, b - 8, {});
      if (b >= 48 && !has(P, b - 16)) {
        vector<const Slice*> ep;
        for (int d : {-1, 1}) {
          int e = b - 16 + d;
          if (!NOEP && e / 8 == 4 && has(W, e)) ep.push_back(find((W & ~bit(e)) | bit(b - 8), B & ~bit(b), false));
        }
        if (EPW && !ep.empty()) continue;
        out(false, find(W, (B & ~bit(b)) | bit(b - 16), false), b - 8, b - 16, ep);
      }
    }
    for (u64 x = W & 0xFF000000000000ull; x;) {
      const int w = pop(x), q = w + 8;
      const u64 V = W & ~bit(w), vpa = pawnsW(V);
      const Slice* t = find(V, B, false);
      for (int wk = 0; wk < 64; wk++)
        for (u64 r = has(bpa, wk) || wk == q ? 0 : lw[wk] & ~bit(q); r;) {
          const int bk = pop(r);
          const u64 occ = V | B | bit(wk) | bit(q);
          bool win = true, loss = false;
          const bool near = has(KA[bk], q) && !has(KA[wk] | vpa, q);
          if (near) {
            win = lone(t->ww, wk, q);
            loss = lone(t->wl, wk, q);
          }
          if (mode == NOT_LOST) win = false, loss = B != 0;
          if (mode == NOT_WON && NEWW) win = NEWW(V, B, wk, bk, q);
          if (mode == WON && B) win = false;
          if (mode == NOT_WON && HOPE2) { u64 p = B & 0xFF00ull; if (HOPE2 == 2 || HOPE2 > 3) p &= ~(occ << 8); if (HOPE2 == 3) p &= 0xA500ull; if (HOPE2 == 5 && V) p = 0; if (p) win = false; }
          if (mode == WON && !near && !has(queenA(q, occ | bit(bk)), bk) && !(KA[bk] & ~queenA(q, occ) & ~KA[wk] & ~vpa))
            win = false; /* stalemate */
          forW(wk, bit(bk), ~0ull, win ? ~0ull : 0, loss ? ~0ull : 0);
        }
    }
    for (u64 x = B & 0xFF00ull; x;) {
      const int b = pop(x), q = b - 8;
      const u64 C = B & ~bit(b), cpa = pawnsB(C);
      const Slice* t = find(W, C, false);
      for (int wk = 0; wk < 64; wk++)
        for (u64 r = wk == q ? 0 : lb[wk] & ~bit(q) & ~wpa; r;) {
          const int bk = pop(r);
          const u64 occ = W | C | bit(bk) | bit(q), guard = KA[bk] | cpa;
          bool win = false, safe = false;
          if (has(KA[wk], q) && !has(guard, q)) {
            win = lone(t->bl, q, bk);
            safe = !lone(t->bw, q, bk);
          }
          if (mode == NOT_WON) {
            if (EXACT) { forB(wk, bit(bk), ~0ull, 0, W && NEWB2(W, C, 0, wk, bk, q) & 1 ? ~0ull : 0); continue; } if (NEWB || NEWB2) { const bool taken = has(KA[wk], q) && !has(guard, q); forB(wk, bit(bk), ~0ull, 0, win || (W && !taken && ((NEWB2 ? NEWB2(W, C, 0, wk, bk, q) : NEWB(W, 0, wk, bk, q)) & 1)) ? ~0ull : 0); continue; }
            forB(wk, bit(bk), ~0ull, 0, hopeful(W) ? (win || (HOPE >= 300 && answered(W, C, wk, bk, q, false)) ? ~0ull : 0) : W ? ~0ull : 0);
            continue;
          }
          if (mode == LOST && (W || stuck(C, wk, bk, q))) safe = true;
          forB(wk, bit(bk), ~0ull, safe ? 0 : ~0ull, win ? ~0ull : 0);
        }
    }
    for (bool more = true; more;) {
      more = false;
      for (int k = 0; k < 64; k++)
        if (lb[k]) {
          const u64 esc = ebn[k] | around(lw[k] & ~S.ww[k]), any = eba[k] | around(lw[k]), bl = lb[k] & ~esc & (any | wpa),
                    bw = winsOnly ? 0 : lb[k] & (ebb[k] | around(S.wl[k]));
          if ((bl & ~S.bl[k]) | (bw & ~S.bw[k])) {
            S.bl[k] |= bl;
            S.bw[k] |= bw;
            more = true;
          }
        }
      for (int k = 0; k < 64; k++)
        if (lw[k]) {
          u64 win = eww[k], esc = ewn[k], any = ewa[k];
          for (u64 a = KA[k] & ~P; a;) {
            const int j = pop(a);
            win |= S.bl[j];
            esc |= lb[j] & ~S.bw[j];
            any |= lb[j];
          }
          const u64 ww = lw[k] & win, wl = winsOnly ? 0 : lw[k] & ~esc & (any | (has(bpa, k) ? ~0ull : 0));
          if ((ww & ~S.ww[k]) | (wl & ~S.wl[k])) {
            S.ww[k] |= ww;
            S.wl[k] |= wl;
            more = true;
          }
        }
    }
  }
  void run(u64 W, u64 B, bool N, int threads) {
    enumerate(W, B, N);
    map<int, vector<Slice*>, greater<int>> layers;
    for (auto& p : all) layers[p.second->prog].push_back(p.second.get());
    for (auto& l : layers) {
      atomic<size_t> next{0};
      auto& v = l.second;
      auto work = [&] {
        for (size_t i; (i = next++) < v.size();) solve(*v[i]);
      };
      vector<thread> ts;
      for (int t = 1; t < threads && (int)v.size() > t; t++) ts.emplace_back(work);
      work();
      for (auto& t : ts) t.join();
    }
  }
};
