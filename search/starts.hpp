/* Every legal placement of the general theorem, mirror images only once, in the same order as `starts` in Proof/General.lean. */
#pragma once
#include "book.hpp"
static vector<u64> pawnSets() {
  const int sqs[8] = {42, 43, 44, 45, 50, 51, 52, 53};
  vector<u64> out;
  for (int m = 0; m < 256; m++)
    if (__builtin_popcount(m) <= 3) {
      u64 P = 0;
      for (int i = 0; i < 8; i++)
        if (m >> (7 - i) & 1) P |= bit(sqs[i]);
      out.push_back(P);
    }
  return out;
}
static vector<Position> allStarts() {
  const auto sets = pawnSets();
  Index seen;
  vector<Position> out;
  for (int K = 0; K < 32; K++)
    for (int k = 32; k < 64; k++)
      for (int n = 0; n < 32; n++)
        for (u64 P : sets) {
          Position p;
          memset(p.at, 0, 64);
          p.turn = 0;
          p.jumped = -1;
          bool ok = true;
          auto put = [&](int s, int m) {
            if (p.at[s]) ok = false;
            p.at[s] = m;
          };
          put(K, WK);
          put(k, BK);
          put(n, WN);
          put(11, WP);
          put(12, WP);
          for (u64 t = P; t;) put(pop(t), BP);
          if (!ok || inCheck(p.at, 8)) continue;
          const u64 c = name(p);
          if (seen.get(c) >= 0) continue;
          seen.put(c, 0);
          out.push_back(p);
        }
  return out;
}
