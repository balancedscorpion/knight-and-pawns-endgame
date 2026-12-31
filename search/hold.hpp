/* Writes a book that shows that a side doesn't lose: a list of positions with that side to move that can't be left, whatever the other side plays.
   Which moves are safe comes from sets.hpp. Of the safe moves it takes the one that adds the fewest positions. */
#pragma once
#include "book.hpp"
#include <deque>
#include <sstream>
#include <fstream>
#include <iostream>
#include <utility>
namespace sets {
#include "sets.hpp"
}
struct Holder {
  unordered_map<u64, int> uses;
  double
      wNew = 100,
      wStep = 0, wKnight = 1,
      wPawn =
          1; // own set-ups in use; what a new one and a pawn step cost, in positions; how much more a position counts for a knight and for each pawn of the other side
  double weight(const Position& p) const {
    double w = 1;
    for (int q = 0; q < 64; q++)
      if (p.at[q] && (p.at[q] & 8) != side) {
        const int m = p.at[q] & 7;
        if (m == WP)
          w *= wPawn;
        else if (m != WK)
          w *= wKnight;
      }
    return w;
  }
  u64 own(const Position& p) const {
    u64 k = 0;
    for (int q = 0; q < 64; q++)
      if (p.at[q] && (p.at[q] & 8) == side) k = k * 1031 + (p.at[q] & 7) * 64 + q + 1;
    return min(k, [&] {
      u64 m = 0;
      for (int r = 0; r < 8; r++)
        for (int c = 7; c >= 0; c--) {
          const int q = 8 * r + c;
          if (p.at[q] && (p.at[q] & 8) == side) m = m * 1031 + (p.at[q] & 7) * 64 + (q ^ 7) + 1;
        }
      return m;
    }());
  }
  int side;
  sets::Solver& s;
  vector<Line> line;
  Index index;
  mt19937_64 rng;
  bool failed = false;
  Holder(int side, sets::Solver& s, u64 seed) : side(side), s(s), rng(seed) {}
  struct Count {
    int K = -1, k = -1, n = -1, extra = -1, own = 0;
    u64 W = 0, B = 0;
  }; // extra: a new piece of the other side. own: new pieces of the book's side
  Count count(const Position& p) const {
    Count c;
    for (int q = 0; q < 64; q++) switch (p.at[q]) {
      case NONE: break;
      case WK: c.K = q; break;
      case BK: c.k = q; break;
      case WN:
        if (c.n < 0) {
          c.n = q;
          break;
        }
        if (side == 0)
          c.own++;
        else
          c.extra = c.extra < 0 ? q : 64;
        break;
      case WP: c.W |= bit(q); break;
      case BP: c.B |= bit(q); break;
      default:
        if ((p.at[q] & 8) == side)
          c.own++;
        else
          c.extra = c.extra < 0 ? q : 64;
      }
    return c;
  }
  /* What the tables say, also about mirror images. what: 0 White to move and wins, 1 White to move and loses, 2 Black to move and White wins, 3 Black to move and Black wins. -1: not in the tables */
  int say(Count c, int what) const {
    const bool N = c.n >= 0;
    const sets::Slice* t = s.find(c.W, c.B, N);
    if (!t) {
      t = s.find(mirror(c.W), mirror(c.B), N);
      if (!t) return -1;
      c.K ^= 7;
      c.k ^= 7;
      if (N) c.n ^= 7;
    }
    const auto& v = what == 0 ? t->ww : what == 1 ? t->wl : what == 2 ? t->bl : t->bw;
    return N ? has(v[sets::at(c.K, c.k)], c.n) : sets::lone(v, c.K, c.k);
  }
  bool noDanger(const Count& c) const {
    return c.extra < 0 && ((!c.W && !c.B && !c.own) || (side ? !c.W && c.n < 0 : !c.B));
  } // the other side has nothing to win with
  /* The other side is to move. Is it certain that it can't win? */
  bool safe(const Position& p) const {
    const Count c = count(p);
    if (noDanger(c)) return true;
    if (c.extra >= 0 || c.own) return false;
    if (p.jumped >= 0) return true; /* (taking in passing is looked at with the answers) */
    return say(c, side ? 0 : 3) == 0;
  }
  /* The book's side is to move. Is it certain that it doesn't lose? */
  bool fine(const Position& p) const {
    const Count c = count(p);
    if (noDanger(c)) return true;
    if (c.own) return false;
    const int v = c.extra >= 0 || p.jumped >= 0 ? -1 : say(c, side ? 2 : 1);
    if (v >= 0) return !v;
    vector<Move> t;
    tries(p, t);
    Position q;
    const bool must = c.extra >= 0 || p.jumped < 0;
    for (auto& m : t)
      if ((!must || (p.at[m.goal] && (p.at[m.goal] & 7) != WP)) && result(p, m, q) && safe(q)) return true;
    vector<Position> l;
    moves(p, l);
    return l.empty() && !inCheck(p.at, side);
  }
  /* Black's book, his move: can he make sure that the knight is gone after `depth` moves at most, without getting into danger? */
  unordered_map<u64, pair<int8_t, int8_t>> hunted; // proven within, not within
  static bool knight(const Position& p) {
    for (int q = 0; q < 64; q++)
      if (p.at[q] == WN) return true;
    return false;
  }
  bool caught(const Position& p, const Position& q, int depth) {
    if (!safe(q)) return false;
    vector<Position> ans;
    moves(q, ans);
    if (!knight(q)) {
      for (auto& a : ans)
        if (!fine(a)) return false;
      return true;
    }
    if (depth < 2) return false;
    for (auto& a : ans)
      if (!fine(a)) return false;
    for (auto& a : ans)
      if (knight(a) && !hunt(a, depth - 1)) return false;
    return !ans.empty();
  }
  bool hunt(const Position& p, int depth) {
    const u64 c = name(p);
    auto i = hunted.find(c);
    if (i != hunted.end()) {
      if (depth >= i->second.first) return true;
      if (depth <= i->second.second) return false;
    } else
      hunted[c] = {100, 0};
    vector<Move> t;
    tries(p, t);
    Position q;
    bool yes = false;
    for (auto& m : t)
      if (result(p, m, q) && caught(p, q, depth)) {
        yes = true;
        break;
      }
    auto& e = hunted[c];
    if (yes)
      e.first = depth;
    else
      e.second = depth;
    return yes;
  }
  int put(const Position& p, vector<int>& todo) {
    const u64 c = name(p);
    int i = index.get(c);
    if (i < 0) {
      i = line.size();
      index.put(c, i);
      line.push_back({c, 0, 0, false});
      todo.push_back(i);
    }
    return i;
  }
  const Holder* old = nullptr;
  vector<u32> asked; // the last list: this one only uses positions of it, and prefers those that come up often
  bool write(const vector<Position>& starts, size_t cap) {
    vector<int> todo;
    for (auto& p : starts) put(p, todo);
    vector<Move> t;
    vector<Position> ans;
    Position q;
    while (!todo.empty()) {
      if (line.size() > cap) return false;
      const int me = todo.back();
      todo.pop_back();
      const Position p = decode(line[me].code, side);
      tries(p, t);
      int pick = -1, legal = 0;
      double low = 1e300;
      vector<Position> best;
      int depth = 0;
      if (!old && side && knight(p)) {
        for (depth = 1; depth <= 5 && !hunt(p, depth); depth++);
        if (depth > 5) depth = 0;
      }
      for (int way = 0; way < 2 && pick < 0; way++)
        for (size_t i = 0; i < t.size(); i++) {
          const bool makes = (t[i].man & 7) != (p.at[t[i].start] & 7);
          if (makes != (way == 1) || !result(p, t[i], q)) continue;
          legal++;
          if (!old && (!safe(q) || (depth && !caught(p, q, depth)))) continue;
          moves(q, ans);
          bool ok = true;
          double fresh = 0;
          for (auto& a : ans) {
            if (index.get(name(a)) >= 0) continue;
            if (old) {
              const int o = old->index.get(name(a));
              if (o < 0 || !old->line[o].done) {
                ok = false;
                break;
              }
              fresh += 1. / (1 + old->asked[o]);
              continue;
            }
            if (!fine(a)) {
              ok = false;
              break;
            }
            fresh += weight(a);
          }
          if (!ok) continue;
          const bool step = (p.at[t[i].start] & 7) == WP && !p.at[t[i].goal];
          auto u = uses.find(own(q));
          const double seen = u == uses.end() ? 0 : u->second;
          const double v = fresh + (step ? wStep : 0) + wNew / (1 + seen) + ans.size() * .008 + rng() % 8 * .001;
          if (v < low) {
            low = v;
            pick = i;
            best = ans;
          }
          if (!fresh && !step) break;
        }
      if (pick < 0) {
        if (!legal && !inCheck(p.at, side)) {
          line[me].play = 0;
          line[me].done = true;
          continue;
        }
        fprintf(stderr, "no move that is safe: %s\n", toFen(p).c_str());
        failed = true;
        return false;
      }
      line[me].play = pick;
      line[me].done = true;
      result(p, t[pick], q);
      uses[own(q)]++;
      for (auto& a : best) put(a, todo);
    }
    asked.assign(line.size(), 0);
    for (auto& l : line) {
      const Position p = decode(l.code, side);
      tries(p, t);
      if (l.play < t.size() && result(p, t[l.play], q)) {
        moves(q, ans);
        for (auto& a : ans) asked[index.get(name(a))]++;
      }
    }
    return true;
  }
  /* in the order in which Lean finds them, and only what is needed */
  vector<Line> tidy(const vector<Position>& starts) const {
    vector<Line> out;
    vector<int> place(line.size(), -1);
    vector<u32> order;
    auto add = [&](int i) {
      if (place[i] < 0) {
        place[i] = order.size();
        order.push_back(i);
      }
    };
    for (auto& p : starts) add(index.get(name(p)));
    vector<Move> t;
    vector<Position> ans;
    Position q;
    for (size_t z = 0; z < order.size(); z++) {
      const Line l = line[order[z]];
      out.push_back(l);
      const Position p = decode(l.code, side);
      tries(p, t);
      if (l.play < t.size() && result(p, t[l.play], q)) {
        moves(q, ans);
        for (auto& a : ans) add(index.get(name(a)));
      }
    }
    return out;
  }
};
static void save(const vector<Line>& l, const string& file) {
  FILE* f = fopen(file.c_str(), "wb");
  for (auto& x : l) {
    fputc(35 + x.play, f);
    fputc(35 + x.rest, f);
  }
  fclose(f);
}
