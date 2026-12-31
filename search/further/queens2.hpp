/* exact endings with two queens, for the search */
#pragma once
#include <map>
#include <mutex>
namespace ex {
#include "qn.hpp"
}
static void setHook(int threads) { ex::init(); ex::initQ(); ex::initBetween(); static ex::Queens Z; static ex::QN T; T.solve(Z, threads); vector<u64>().swap(T.LW); vector<u64>().swap(T.LB); vector<u64>().swap(T.ww); Z.qnB = &T.bw; fprintf(stderr, "queen and knight against queen: done\n");
  /* White to move, no white queen yet. Black's other pawns are left out: that's mostly to White's advantage. A new rook, bishop or knight counts as won for White. */
  HOOK = [](const Fight& p) { if (p.Q >= 0) return false; if (p.xt) return true; if (!p.W) return false; const ex::QX& T = Z.get(p.W, p.N >= 0 ? 1 : 0); return has(T.ww[ex::at3(p.K, p.k, p.x)], p.N >= 0 ? p.N : 0); }; }
