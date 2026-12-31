/* Works backwards from checkmate, for one placement of the pawns after the other.
     White: king, one to three pawns, with or without the knight.   Black: king and up to three pawns.
   Pawns never go back, so the later placements are finished first. The values are the number of moves White still needs at most.
   White plays by a few rules of his own, which can only make things look worse for him:
     - no pawn takes a step while Black has a pawn (taking is fine), except where maySteps() allows it
     - he promotes only when Black has no pawns left and the knight, if there is one, stands on one of the `posts`,
       always to a queen, and then the knight and the other pawn stand still
     - when Black has no pawns left, only the pawn in front walks (unless onlyFront is off)
     - a pawn that Black promotes has to be taken at once
       (his own queen may be taken if that wins, too: she can lure Black's king away)
   Mirror images (a-file and h-file swapped) are stored once: flipping a square is s ^ 7. */
#pragma once
#include <algorithm>
#include <atomic>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <thread>
#include <unordered_map>
#include "rules.hpp"
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
const u8 NO = 255, BAD = 254; // not won; not a legal position
static int THREADS = 4;
static inline u64 bit(int s) { return 1ull << s; }
static inline bool has(u64 b, int s) { return b >> s & 1; }
static inline int pop(u64& b) {
  int s = __builtin_ctzll(b);
  b &= b - 1;
  return s;
}
static inline int cnt(u64 b) { return __builtin_popcountll(b); }
static inline u64 mirror(u64 b) {
  const u64 a = 0x5555555555555555ull, c = 0x3333333333333333ull, d = 0x0F0F0F0F0F0F0F0Full;
  b = (b >> 1 & a) | (b & a) << 1;
  b = (b >> 2 & c) | (b & c) << 2;
  return (b >> 4 & d) | (b & d) << 4;
}
static u64 KA[64], NA[64], WPA[64], BPA[64]; // what a king, a knight, a white pawn, a black pawn attacks
static void prepare() {
  int8_t none[64] = {};
  int a[32];
  for (int s = 0; s < 64; s++) {
    auto all = [&](int man) {
      u64 b = 0;
      for (int i = attacks(none, man, s, a); i--;) b |= bit(a[i]);
      return b;
    };
    KA[s] = all(WK);
    NA[s] = all(WN);
    WPA[s] = all(WP);
    BPA[s] = all(BP);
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
  for (auto& d : AROUND)
    for (int t = step(s, d[0], d[1]); t >= 0; t = step(t, d[0], d[1])) {
      a |= bit(t);
      if (has(occ, t)) break;
    }
  return a;
}
static bool onlyFront = true; // when Black has no pawns left: does only the pawn in front walk?
static u64 front(u64 W) { return onlyFront ? W & (0xFFull << (63 - __builtin_clzll(W)) / 8 * 8) : W; }

static function<bool(u64, u64)> mayStep = [](u64, u64 B) { return !B; };
static u64 posts = ~0ull; // where the knight may stand while a pawn promotes (or it is gone)

/* ---- after promotion: king and queen mate, W (a pawn or none) and the knight on n (or -1) stand still ---- */
static inline int qat(int wk, int bk, int q) { return wk << 12 | bk << 6 | q; }
static const int FLIP3 = 7 << 12 | 7 << 6 | 7, FLIP2 = 7 << 6 | 7;
typedef uint16_t u16; // (cw, cb: how much there is to prove, see book.hpp)
struct Queen {
  once_flag once;
  vector<u8> w, b;
  vector<u16> cw, cb;
  u64 W;
  int n;
  bool used = false;
};
struct QRef {
  Queen* t = nullptr;
  int flip = 0;
};
static Queen queens[(65 + 64 * 64) * 65];
static int queenId(u64 W, int n) {
  const int a = W ? __builtin_ctzll(W) : -1, b = W & (W - 1) ? __builtin_ctzll(W & (W - 1)) : -1;
  return (b < 0 ? a + 1 : 65 + 64 * a + b) * 65 + n + 1;
}
static QRef queen(u64 W, int n);
static void solveQueen(Queen& S, u64 W, int n) {
  const u64 N = n < 0 ? 0 : bit(n), fix = W | N, guard = pawnsW(W) | (n < 0 ? 0 : NA[n]);
  S.w.assign(1 << 18, BAD);
  S.b.assign(1 << 18, BAD);
  vector<u8> in(1 << 18), top(1 << 18);
  vector<vector<u32>> todoW(80), todoB(80);
  QRef noPawn[64], noKnight{};
  for (u64 t = W; t;) {
    const int s = pop(t);
    noPawn[s] = queen(W & ~bit(s), n);
  }
  if (N) noKnight = queen(W, -1);
  for (int wk = 0; wk < 64; wk++)
    if (!has(fix, wk))
      for (int q = 0; q < 64; q++)
        if (!has(fix, q) && q != wk) {
          const u64 see = queenA(q, fix | bit(wk)) | guard | KA[wk];
          for (int bk = 0; bk < 64; bk++)
            if (!has(fix, bk) && bk != wk && bk != q && !has(KA[wk], bk)) {
              const int i = qat(wk, bk, q);
              if (!has(see, bk)) S.w[i] = NO;
              S.b[i] = NO;
            }
        }
  for (int i = 0; i < 1 << 18; i++)
    if (S.b[i] != BAD) {
      const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
      int free = 0, most = -1;
      bool lost = false;
      auto see = [&](u8 v) {
        if (v == NO)
          lost = true;
        else if (v != BAD)
          most = max(most, (int)v);
      };
      for (u64 t = KA[bk]; t;) {
        const int s = pop(t);
        if (s == q) {
          if (!has(guard | KA[wk], s)) lost = true;
        } else if (has(W, s))
          see(noPawn[s].t->w[qat(wk, s, q) ^ noPawn[s].flip]);
        else if (s == n)
          see(noKnight.t->w[qat(wk, s, q) ^ noKnight.flip]);
        else if (S.w[qat(wk, s, q)] != BAD)
          free++;
      }
      in[i] = free;
      top[i] = max(most, 0);
      if (lost)
        in[i] = 255;
      else if (!free) {
        if (most >= 0)
          todoB[most].push_back(i);
        else if (has(guard | queenA(q, fix | bit(wk) | bit(bk)), bk))
          todoB[0].push_back(i);
        else
          in[i] = 255;
      }
    }
  for (int v = 0; v < 79; v++) {
    for (size_t k = 0; k < todoW[v].size(); k++) {
      const int i = todoW[v][k];
      if (S.w[i] != NO) continue;
      S.w[i] = v;
      const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
      for (u64 t = KA[bk]; t;) {
        const int j = qat(wk, pop(t), q);
        if (S.b[j] == NO && in[j] != 255 && !--in[j]) todoB[max((int)top[j], v)].push_back(j);
      }
    }
    for (size_t k = 0; k < todoB[v].size(); k++) {
      const int i = todoB[v][k];
      if (S.b[i] != NO) continue;
      S.b[i] = v;
      const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
      auto from = [&](int j) {
        if (S.w[j] == NO) todoW[v + 1].push_back(j);
      };
      for (u64 t = KA[wk]; t;) from(qat(pop(t), bk, q));
      for (u64 t = queenA(q, fix | bit(wk) | bit(bk)) & ~(fix | bit(wk) | bit(bk)); t;) from(qat(wk, bk, pop(t)));
    }
  }
}
static QRef queen(u64 W, int n) {
  const int a = queenId(W, n), b = queenId(mirror(W), n < 0 ? -1 : n ^ 7);
  if (b < a) {
    QRef r = queen(mirror(W), n < 0 ? -1 : n ^ 7);
    return {r.t, r.flip ^ FLIP3};
  }
  Queen& q = queens[a];
  call_once(q.once, [&] {
    q.W = W;
    q.n = n;
    solveQueen(q, W, n);
    q.used = true;
  });
  return {&q, 0};
}

static QRef queenKnown(u64 W, int n) {
  const int a = queenId(W, n), b = queenId(mirror(W), n < 0 ? -1 : n ^ 7);
  Queen& q = queens[min(a, b)];
  return {q.used ? &q : nullptr, b < a ? FLIP3 : 0};
}

/* ---- before that ---- */
struct Table {
  u64 W, B;
  bool N;
  int late;
  vector<u8> w, b;
  vector<u16> cw, cb;
};
struct Ref {
  Table* t = nullptr;
  int flip = 0;
};
static inline int at(bool N, int wk, int bk, int n) { return N ? wk << 12 | bk << 6 | n : wk << 6 | bk; }
static u64 keyOf(u64 W, u64 B, bool N) {
  u64 k = N;
  int i = 0;
  for (; W; i++) k = k * 65 + pop(W) + 1;
  for (; i < 3; i++) k *= 65;
  for (i = 0; B; i++) k = k * 65 + pop(B) + 1;
  for (; i < 3; i++) k *= 65;
  return k;
}
static unordered_map<u64, unique_ptr<Table>> tables;
static Ref find(u64 W, u64 B, bool N) {
  const u64 a = keyOf(W, B, N), b = keyOf(mirror(W), mirror(B), N);
  auto i = tables.find(min(a, b));
  return i == tables.end() ? Ref{} : Ref{i->second.get(), a <= b ? 0 : N ? FLIP3 : FLIP2};
}
static inline u8 getW(const Ref& r, u64 W, bool N, int wk, int bk, int n) {
  return r.t ? r.t->w[at(N, wk, bk, n) ^ r.flip] : has(pawnsW(W) | KA[wk] | (N ? NA[n] : 0), bk) ? BAD : NO;
}
static inline u8 getB(const Ref& r, u64 B, bool N, int wk, int bk, int n) {
  return r.t ? r.t->b[at(N, wk, bk, n) ^ r.flip] : has(pawnsB(B) | KA[bk], wk) ? BAD : NO;
}

struct Way {
  u64 W, B;
  int mid, to;
  vector<pair<u64, u64>> passing;
  Ref t;
  vector<Ref> p;
}; // a pawn move; passing: what taking in passing leads to (for Black after a move of White's, for White after a move of Black's)
static vector<Way> waysW(u64 W, u64 B) {
  vector<Way> out;
  const u64 occ = W | B;
  if (mayStep(W, B))
    for (u64 x = B ? W : front(W); x;) {
      const int s = pop(x);
      if (s >= 48 || has(occ, s + 8)) continue;
      out.push_back({(W & ~bit(s)) | bit(s + 8), B, -1, s + 8, {}, {}, {}});
      if (s < 16 && !has(occ, s + 16)) {
        Way y{(W & ~bit(s)) | bit(s + 16), B, s + 8, s + 16, {}, {}, {}};
        for (int d : {-1, 1}) {
          const int e = s + 16 + d;
          if (e / 8 == 3 && has(B, e)) y.passing.push_back({W & ~bit(s), (B & ~bit(e)) | bit(s + 8)});
        }
        out.push_back(y);
      }
    }
  for (u64 x = W; x;) {
    const int s = pop(x);
    for (u64 t = WPA[s] & B; t;) {
      const int g = pop(t);
      out.push_back({(W & ~bit(s)) | bit(g), B & ~bit(g), -1, g, {}, {}, {}});
    }
  }
  return out;
}
static vector<Way> waysB(u64 W, u64 B) { // (without promotions, and without taking the knight)
  vector<Way> out;
  const u64 occ = W | B;
  for (u64 x = B; x;) {
    const int s = pop(x);
    if (s < 16) continue;
    const u64 C = B & ~bit(s);
    if (!has(occ, s - 8)) {
      out.push_back({W, C | bit(s - 8), -1, s - 8, {}, {}, {}});
      if (s >= 48 && !has(occ, s - 16)) {
        Way y{W, C | bit(s - 16), s - 8, s - 16, {}, {}, {}};
        for (int d : {-1, 1}) {
          const int e = s - 16 + d;
          if (e / 8 == 4 && has(W, e)) y.passing.push_back({(W & ~bit(e)) | bit(s - 8), C});
        }
        out.push_back(y);
      }
    }
    for (u64 t = BPA[s] & W; t;) {
      const int g = pop(t);
      out.push_back({W & ~bit(g), C | bit(g), -1, g, {}, {}, {}});
    }
  }
  return out;
}
/* Black promotes on s: White has to take there at once. */
static u8 promotesB(u64 W, u64 B, bool N, int wk, int bk, int n, int from, int s) {
  const bool M = N && s != n;
  if (has(pawnsW(W) | (M ? NA[n] : 0) | KA[wk], bk)) return BAD;
  const u64 C = B & ~bit(from);
  const Ref t = find(W, C, M);
  u8 best = NO;
  if (has(KA[wk], s)) {
    const u8 v = getB(t, C, M, s, bk, n);
    if (v < BAD) best = min(best, v);
  }
  if (M && has(NA[n], s)) {
    const u8 v = getB(t, C, M, wk, bk, s);
    if (v < BAD) best = min(best, v);
  }
  return best < BAD ? best + 1 : NO;
}
/* White has just made a queen on q; W are the pawns he has left. If she can be taken, that has to lose, too. Calls see(moves, table, place, needs?) for every answer. */
template <class See> static bool eachAnswer(u64 W, int n, int wk, int bk, int q, See see) {
  const QRef r = queen(W, n);
  const u64 guard = pawnsW(W) | (n < 0 ? 0 : NA[n]) | KA[wk];
  if (!has(KA[bk], q) || has(guard, q)) return false; // (she can't be taken: the queen's own table has the answer)
  const Ref t = find(W, 0, n >= 0);
  if (!t.t) return see((Table*)nullptr, 0), true;
  see(t.t, at(n >= 0, wk, q, n) ^ t.flip);
  for (u64 x = KA[bk] & ~bit(q); x;) {
    const int s = pop(x);
    const QRef u = has(W, s) ? queen(W & ~bit(s), n) : s == n ? queen(W, -1) : r;
    see(u.t, qat(wk, s, q) ^ u.flip);
  }
  return true;
}
static u8 queened(u64 W, int n, int wk, int bk, int q) {
  int most = 0;
  const bool taken = eachAnswer(W, n, wk, bk, q, [&](auto* t, int i) {
    const u8 v = t ? t->w[i] : NO;
    if (v == NO)
      most = NO;
    else if (v != BAD && most != NO)
      most = max(most, (int)v);
  });
  if (taken) return most;
  const QRef r = queen(W, n);
  return r.t->b[qat(wk, bk, q) ^ r.flip];
}
struct Scratch {
  vector<u8> in, top;
  vector<vector<u32>> todoW, todoB;
  Scratch() : in(1 << 18), top(1 << 18), todoW(256), todoB(256) {}
};
static void solve(Table& S, Scratch& x) {
  const u64 W = S.W, B = S.B, P = W | B, wpa = pawnsW(W), bpa = pawnsB(B);
  const bool N = S.N;
  const int nn = N ? 64 : 1, size = N ? 1 << 18 : 1 << 12;
  S.w.assign(size, BAD);
  S.b.assign(size, BAD);
  auto link = [&](vector<Way> v) {
    for (auto& y : v) {
      y.t = find(y.W, y.B, N);
      for (auto& e : y.passing) y.p.push_back(find(e.first, e.second, N));
    }
    return v;
  };
  const auto ww = link(waysW(W, B)), wb = link(waysB(W, B));
  Ref takeB[64], takeW[64], noKnight = N ? find(W, B, false) : Ref{}, byPawn[64][2];
  for (u64 t = B; t;) {
    int s = pop(t);
    takeB[s] = find(W, B & ~bit(s), N);
    if (N)
      for (u64 a = BPA[s] & ~P; a;) {
        int g = pop(a);
        byPawn[s][g % 8 > s % 8] = find(W, (B & ~bit(s)) | bit(g), false);
      }
  }
  for (u64 t = W; t;) {
    int s = pop(t);
    takeW[s] = find(W & ~bit(s), B, N);
  }
  for (int wk = 0; wk < 64; wk++)
    if (!has(P, wk))
      for (int bk = 0; bk < 64; bk++)
        if (!has(P, bk) && wk != bk && !has(KA[wk], bk))
          for (int n = 0; n < nn; n++)
            if (!N || (n != wk && n != bk && !has(P, n))) {
              const int i = at(N, wk, bk, n);
              if (!has(wpa | (N ? NA[n] : 0), bk)) S.w[i] = NO;
              if (!has(bpa, wk)) S.b[i] = NO;
            }
  for (auto& v : x.todoW) v.clear();
  for (auto& v : x.todoB) v.clear();
  for (int i = 0; i < size; i++) {
    if (S.w[i] == BAD && S.b[i] == BAD) continue;
    const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : -1;
    const u64 occ = bit(wk) | bit(bk) | (N ? bit(n) : 0);
    if (S.b[i] != BAD) {
      int free = 0, most = -1;
      bool lost = false;
      auto see = [&](u8 v) {
        if (v == NO)
          lost = true;
        else if (v != BAD)
          most = max(most, (int)v);
      };
      for (u64 t = KA[bk] & ~B; t;) {
        const int s = pop(t);
        if (has(W, s))
          see(getW(takeW[s], W & ~bit(s), N, wk, s, n));
        else if (s == n)
          see(getW(noKnight, W, false, wk, s, -1));
        else if (S.w[at(N, wk, s, n)] != BAD)
          free++;
      }
      for (auto& y : wb)
        if (!has(occ, y.to) && (y.mid < 0 || !has(occ, y.mid))) {
          u8 v = getW(y.t, y.W, N, wk, bk, n);
          if (v != BAD)
            for (size_t e = 0; e < y.p.size(); e++) {
              const u8 u = getB(y.p[e], y.passing[e].second, N, wk, bk, n);
              if (u < BAD && u + 1 < v) v = u + 1;
            }
          see(v);
        }
      for (u64 t = B; t;) {
        const int b = pop(t);
        if (N && has(BPA[b], n)) see(b < 16 ? promotesB(W, B, N, wk, bk, n, b, n) : getW(byPawn[b][n % 8 > b % 8], W, false, wk, bk, -1));
        if (b < 16 && !has(occ, b - 8)) see(promotesB(W, B, N, wk, bk, n, b, b - 8));
        if (b < 16)
          for (u64 a = BPA[b] & W; a;) see(promotesB(W & ~bit(pop(a)), B, N, wk, bk, n, b, 0) == BAD ? BAD : NO);
      }
      x.in[i] = free;
      x.top[i] = max(most, 0);
      if (lost)
        x.in[i] = 255;
      else if (!free) {
        if (most >= 0)
          x.todoB[most].push_back(i);
        else if (has(wpa | (N ? NA[n] : 0), bk))
          x.todoB[0].push_back(i);
        else
          x.in[i] = 255;
      }
    }
    if (S.w[i] != BAD) {
      u8 best = NO;
      auto see = [&](u8 v) {
        if (v < BAD) best = min(best, v);
      };
      for (u64 t = KA[wk] & B; t;) {
        const int s = pop(t);
        see(getB(takeB[s], B & ~bit(s), N, s, bk, n));
      }
      if (N)
        for (u64 t = NA[n] & B; t;) {
          const int s = pop(t);
          see(getB(takeB[s], B & ~bit(s), N, wk, bk, s));
        }
      for (auto& y : ww)
        if (!has(occ, y.to) && (y.mid < 0 || !has(occ, y.mid))) {
          u8 v = getB(y.t, y.B, N, wk, bk, n);
          if (v == BAD) continue;
          for (size_t e = 0; e < y.p.size() && v != NO; e++) {
            const u8 u = getW(y.p[e], y.passing[e].first, N, wk, bk, n);
            if (u == NO)
              v = NO;
            else if (u != BAD)
              v = max(v, u);
          }
          see(v);
        }
      if (!B && (!N || has(posts, n)))
        for (u64 t = front(W) >> 48 << 48; t;) {
          const int s = pop(t);
          if (!has(occ, s + 8)) see(queened(W & ~bit(s), n, wk, bk, s + 8));
        }
      if (best < 200) x.todoW[best + 1].push_back(i);
    }
  }
  for (int v = 0; v < 220; v++) {
    for (size_t k = 0; k < x.todoW[v].size(); k++) {
      const int i = x.todoW[v][k];
      if (S.w[i] != NO) continue;
      S.w[i] = v;
      const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : 0;
      for (u64 t = KA[bk]; t;) {
        const int j = at(N, wk, pop(t), n);
        if (S.b[j] == NO && x.in[j] != 255 && !--x.in[j]) x.todoB[max((int)x.top[j], v)].push_back(j);
      }
    }
    for (size_t k = 0; k < x.todoB[v].size(); k++) {
      const int i = x.todoB[v][k];
      if (S.b[i] != NO) continue;
      S.b[i] = v;
      const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : 0;
      auto from = [&](int j) {
        if (S.w[j] == NO) x.todoW[v + 1].push_back(j);
      };
      for (u64 t = KA[wk]; t;) from(at(N, pop(t), bk, n));
      if (N)
        for (u64 t = NA[n]; t;) from(at(N, wk, bk, pop(t)));
    }
  }
}
static void parallel(size_t n, function<void(size_t, int)> go) {
  atomic<size_t> next{0};
  vector<thread> ts;
  for (int t = 0; t < THREADS; t++)
    ts.emplace_back([&, t] {
      for (size_t i; (i = next++) < n;) go(i, t);
    });
  for (auto& t : ts) t.join();
}
/* All placements that can come up from the given ones, solved. */
static void solveAll(const vector<Table>& from) {
  vector<Table*> todo;
  auto add = [&](u64 W, u64 B, bool N) {
    if (!W) return;
    if (keyOf(mirror(W), mirror(B), N) < keyOf(W, B, N)) W = mirror(W), B = mirror(B);
    auto& p = tables[keyOf(W, B, N)];
    if (p) return;
    int late = (N ? 0 : 100) + 100 * (6 - cnt(W) - cnt(B));
    for (u64 t = W; t;) late += pop(t) / 8;
    for (u64 t = B; t;) late += 7 - pop(t) / 8;
    p.reset(new Table{W, B, N, late, {}, {}, {}, {}});
    todo.push_back(p.get());
  };
  for (auto& t : from) add(t.W, t.B, t.N);
  while (!todo.empty()) {
    const u64 W = todo.back()->W, B = todo.back()->B;
    const bool N = todo.back()->N;
    todo.pop_back();
    if (N) add(W, B, false);
    for (u64 t = B; t;) add(W, B & ~bit(pop(t)), N);
    for (u64 t = W; t;) add(W & ~bit(pop(t)), B, N);
    for (auto& y : waysW(W, B)) {
      add(y.W, y.B, N);
      for (auto& e : y.passing) add(e.first, e.second, N);
    }
    for (auto& y : waysB(W, B)) {
      add(y.W, y.B, N);
      for (auto& e : y.passing) add(e.first, e.second, N);
    }
    if (N)
      for (u64 t = B; t;) {
        const int b = pop(t);
        if (b >= 16)
          for (u64 a = BPA[b] & ~(W | B); a;) add(W, (B & ~bit(b)) | bit(pop(a)), false);
      }
  }
  map<int, vector<Table*>, greater<int>> layers;
  for (auto& p : tables)
    if (p.second->w.empty()) layers[p.second->late].push_back(p.second.get());
  vector<Scratch> xs(THREADS);
  for (auto& l : layers) {
    sort(l.second.begin(), l.second.end(), [](Table* a, Table* b) { return a->N > b->N; });
    parallel(l.second.size(), [&](size_t i, int t) { solve(*l.second[i], xs[t]); });
  }
}
