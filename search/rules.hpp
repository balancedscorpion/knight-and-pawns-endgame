/* The rules of chess once more, move for move in the same order as Proof/Rules.lean: a book only names the place of a move in that list.
   Nothing in this folder has to be trusted. If it goes wrong, Lean doesn't accept the book. */
#pragma once
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
typedef uint64_t u64;
enum Man : int8_t { NONE = 0, WP = 1, WN, WB, WR, WQ, WK, BP = 9, BN, BB, BR, BQ, BK }; // +8 for Black
struct Position {
  int8_t at[64];
  int8_t turn, jumped;
  bool operator==(const Position& o) const { return !memcmp(at, o.at, 64) && turn == o.turn && jumped == o.jumped; }
}; // turn: 0 White, 8 Black. jumped: -1 for none
struct Move {
  int start, goal, man, passed, over;
};
static const int AROUND[8][2] = {{0, 1}, {0, -1}, {1, 0},  {-1, 0},
                                 {1, 1}, {1, -1}, {-1, 1}, {-1, -1}}; // first the rook's four, then the bishop's
static const int LEAPS[8][2] = {{1, 2}, {2, 1}, {2, -1}, {1, -2}, {-1, -2}, {-2, -1}, {-2, 1}, {-1, 2}};
static inline int step(int s, int x, int y) {
  int f = s % 8 + x, r = s / 8 + y;
  return f >= 0 && f < 8 && r >= 0 && r < 8 ? 8 * r + f : -1;
}
static int attacks(const int8_t* at, int man, int s, int* out) {
  int n = 0, kind = man & 7, up = man & 8 ? -1 : 1;
  if (kind == WP) {
    for (int x : {-1, 1}) {
      int t = step(s, x, up);
      if (t >= 0) out[n++] = t;
    }
  } else if (kind == WN || kind == WK)
    for (auto& d : kind == WN ? LEAPS : AROUND) {
      int t = step(s, d[0], d[1]);
      if (t >= 0) out[n++] = t;
    }
  else
    for (int i = kind == WB ? 4 : 0; i < (kind == WR ? 4 : 8); i++)
      for (int t = step(s, AROUND[i][0], AROUND[i][1]); t >= 0; t = step(t, AROUND[i][0], AROUND[i][1])) {
        out[n++] = t;
        if (at[t]) break;
      }
  return n;
}
static bool attacked(const int8_t* at, int side, int t) {
  int a[32];
  for (int s = 0; s < 64; s++)
    if (at[s] && (at[s] & 8) == side) {
      int n = attacks(at, at[s], s, a);
      for (int i = 0; i < n; i++)
        if (a[i] == t) return true;
    }
  return false;
}
static bool inCheck(const int8_t* at, int side) {
  for (int s = 0; s < 64; s++)
    if (at[s] == WK + side) return attacked(at, side ^ 8, s);
  return false;
}
static void tries(const Position& p, std::vector<Move>& out) {
  out.clear();
  int a[32];
  const int up = p.turn ? -1 : 1, home = p.turn ? 6 : 1;
  auto arrive = [&](int s, int t) {
    if (t < 8 || t > 55)
      for (int k : {WQ, WR, WB, WN}) out.push_back({s, t, k + p.turn, -1, -1});
    else
      out.push_back({s, t, WP + p.turn, -1, -1});
  };
  for (int s = 0; s < 64; s++) {
    const int m = p.at[s];
    if (!m || (m & 8) != p.turn) continue;
    if ((m & 7) == WP) {
      const int t = step(s, 0, up);
      if (t >= 0 && !p.at[t]) {
        arrive(s, t);
        if (s / 8 == home) {
          int u = step(s, 0, 2 * up);
          if (u >= 0 && !p.at[u]) out.push_back({s, u, m, -1, t});
        }
      }
      const int n = attacks(p.at, m, s, a);
      for (int i = 0; i < n; i++) {
        if (p.at[a[i]]) {
          if ((p.at[a[i]] & 8) != p.turn) arrive(s, a[i]);
        } else if (p.jumped == a[i])
          out.push_back({s, a[i], m, step(a[i], 0, -up), -1});
      }
    } else {
      const int n = attacks(p.at, m, s, a);
      for (int i = 0; i < n; i++)
        if (!p.at[a[i]] || (p.at[a[i]] & 8) != p.turn) out.push_back({s, a[i], m, -1, -1});
    }
  }
}
static bool result(const Position& p, const Move& m, Position& q) {
  q = p;
  q.at[m.start] = 0;
  if (m.passed >= 0) q.at[m.passed] = 0;
  q.at[m.goal] = m.man;
  q.turn = p.turn ^ 8;
  q.jumped = -1;
  if (m.over >= 0)
    for (int s = 0; s < 64; s++)
      if (q.at[s] == WP + q.turn) {
        int a[2], n = attacks(q.at, q.at[s], s, a);
        for (int i = 0; i < n; i++)
          if (a[i] == m.over) q.jumped = m.over;
      }
  return !inCheck(q.at, p.turn);
}
static void moves(const Position& p, std::vector<Position>& out) {
  std::vector<Move> t;
  tries(p, t);
  out.clear();
  Position q;
  for (auto& m : t)
    if (result(p, m, q)) out.push_back(q);
}
static u64 encode(const Position& p) {
  static const int PIECE[16] = {0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 4, 7, 6, 5, 0, 0};
  u64 K = 0, k = 0, white = 0, black = 0, others = 0;
  for (int s = 0; s < 64; s++) switch (p.at[s]) {
    case NONE: break;
    case WK: K = s; break;
    case BK: k = s; break;
    case WP: white = white * 49 + s - 7; break;
    case BP: black = black * 49 + s - 7; break;
    default: others = others * 513 + 1 + 64 * PIECE[p.at[s]] + s;
    }
  return K + 64 * (k + 64 * (white + 2401 * (black + 117649ull * ((p.jumped < 0 ? 0 : 1 + p.jumped % 8) + 9 * others))));
}
static Position fromFen(const std::string& f) {
  Position p;
  memset(p.at, 0, 64);
  p.turn = 0;
  p.jumped = -1;
  int r = 7, c = 0;
  size_t i = 0;
  const std::string L = " PNBRQK  pnbrqk";
  for (; i < f.size() && f[i] != ' '; i++) {
    if (f[i] == '/') {
      r--;
      c = 0;
    } else if (isdigit(f[i]))
      c += f[i] - '0';
    else
      p.at[8 * r + c++] = L.find(f[i]);
  }
  if (i + 1 < f.size()) p.turn = f[i + 1] == 'b' ? 8 : 0;
  size_t j = f.find(' ', i + 1);
  j = j == std::string::npos ? j : f.find(' ', j + 1);
  if (j != std::string::npos && j + 2 < f.size() && f[j + 1] != '-') p.jumped = 8 * (f[j + 2] - '1') + f[j + 1] - 'a';
  return p;
}
static std::string toFen(const Position& p) {
  std::string o;
  const std::string L = " PNBRQK  pnbrqk";
  for (int r = 7; r >= 0; r--) {
    int gap = 0;
    for (int c = 0; c < 8; c++) {
      int m = p.at[8 * r + c];
      if (!m) {
        gap++;
        continue;
      }
      if (gap) o += char('0' + gap);
      gap = 0;
      o += L[m];
    }
    if (gap) o += char('0' + gap);
    if (r) o += '/';
  }
  return o + (p.turn ? " b - " : " w - ") +
         (p.jumped < 0 ? std::string("-") : std::string(1, 'a' + p.jumped % 8) + char('1' + p.jumped / 8)) + " 0 1";
}
