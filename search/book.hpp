/* Writes a book for a win from the tables: one move for every position that can come up from the given starts (mirror images count as one).
   Two signs per position, in the order in which Book.load finds them again: the place of the move in the list of tries, and how many more moves it takes.

   A short book is what matters. So every position gets a cost, a guess at how many lines it adds:
     White to move: its price + the cheapest move.   Black to move: the costs of all answers added up.
   The price is 1 if the last book doesn't have the position, and 1 / (number of ways that lead to it) if it does.
   Then the book is written again by those costs, and so on. */
#pragma once
#include "tables.hpp"
#include <chrono>
#include <cmath>
#include <random>
static Position mirrored(const Position& p) {
  Position q;
  for (int s = 0; s < 64; s++) q.at[s ^ 7] = p.at[s];
  q.turn = p.turn;
  q.jumped = p.jumped < 0 ? -1 : p.jumped ^ 7;
  return q;
}
static u64 name(const Position& p) { return min(encode(p), encode(mirrored(p))); }
static Position decode(u64 c, int turn) {
  static const int8_t MAN[8] = {WN, WQ, WR, WB, BN, BQ, BR, BB};
  Position p;
  memset(p.at, 0, 64);
  p.turn = turn;
  p.jumped = -1;
  auto take = [&](u64 m) {
    u64 x = c % m;
    c /= m;
    return x;
  };
  const int K = take(64), k = take(64);
  u64 w = take(2401), b = take(117649);
  const int o = take(9);
  p.at[K] = WK;
  p.at[k] = BK;
  for (; w; w /= 49)
    if (w % 49) p.at[w % 49 + 7] = WP;
  for (; b; b /= 49)
    if (b % 49) p.at[b % 49 + 7] = BP;
  if (o) p.jumped = (turn ? 16 : 40) + o - 1;
  for (; c; c /= 513) p.at[(c % 513 - 1) % 64] = MAN[(c % 513 - 1) / 64];
  return p;
}
static int SIDE = 0; // whose book it is: 0 White, 8 Black. Black's is written with the board turned around and the colors swapped
static inline int turned(int s) { return SIDE ? s ^ 56 : s; }
struct Men {
  int wk = -1, bk = -1, n = -1, q = -1, extra = -1;
  u64 W = 0, B = 0;
};
static Men menOf(const Position& p) {
  Men m;
  for (int z = 0; z < 64; z++) {
    const int s = turned(z), man = p.at[z] ? p.at[z] ^ SIDE : 0;
    switch (man) {
    case NONE: break;
    case WK: m.wk = s; break;
    case BK: m.bk = s; break;
    case WN: m.n = s; break;
    case WQ:
      if (m.q >= 0)
        m.extra = 64;
      else
        m.q = s;
      break;
    case WP: m.W |= bit(s); break;
    case BP: m.B |= bit(s); break;
    default: m.extra = m.extra < 0 ? s : 64;
    }
  }
  return m;
}

/* ---- costs, as logarithms in 16 bits ---- */
const u16 CNO = 65535, CBAD = 65534;
static vector<double> lin(65536);
static u16 ONE;
static inline u16 enc(double x) {
  if (x <= 0) return 0;
  const double v = ceil(512 * (log2(x) + 40) - 1e-9);
  return v < 1 ? 1 : v > 65000 ? 65000 : (u16)v;
}
typedef unordered_map<const void*, vector<pair<u32, u16>>> Prices;
static Prices prices;
struct CScratch {
  vector<u8> in;
  vector<double> sum;
  vector<u16> price;
  vector<vector<u32>> todo;
  int low;
  CScratch() : in(1 << 18), sum(1 << 18), price(1 << 18), todo(65536) {}
};
static inline u16 add(u16 price, u16 b) { return max<int>(b + 1, enc(lin[price] + (b ? lin[b] : 0))); }
static void setPrices(CScratch& x, const void* t, int size) {
  fill(x.price.begin(), x.price.begin() + size, ONE);
  auto i = prices.find(t);
  if (i != prices.end())
    for (auto& e : i->second) x.price[e.first] = e.second;
  x.low = 65535;
}
/* the common part: cheapest first */
template <class T, class From, class To>
static void settleCosts(T& S, CScratch& x, const vector<u32>& first, From blackFrom, To whiteFrom) {
  auto ready = [&](int i) {
    whiteFrom(i, [&](int j) {
      if (S.w[j] >= BAD) return;
      const u16 v = add(x.price[j], S.cb[i]);
      if (v < S.cw[j]) {
        S.cw[j] = v;
        x.todo[v].push_back(j);
        x.low = min(x.low, (int)v);
      }
    });
  };
  for (u32 i : first) ready(i);
  for (int v = x.low; v < 65001; v++) {
    auto& l = x.todo[v];
    if (l.empty()) continue;
    for (size_t k = 0; k < l.size(); k++) {
      const int i = l[k];
      if (S.cw[i] != v) continue;
      blackFrom(i, [&](int j) {
        if (S.cb[j] != CNO || x.in[j] == 255) return;
        x.sum[j] += lin[v];
        if (!--x.in[j]) {
          x.in[j] = 255;
          S.cb[j] = enc(x.sum[j]);
          ready(j);
        }
      });
    }
    l.clear();
  }
}
static void costQueen(Queen& S, CScratch& x) {
  const u64 W = S.W, fix = W | (S.n < 0 ? 0 : bit(S.n));
  const int n = S.n;
  S.cw.assign(1 << 18, CBAD);
  S.cb.assign(1 << 18, CBAD);
  setPrices(x, &S, 1 << 18);
  QRef noPawn[64], noKnight{};
  for (u64 t = W; t;) {
    const int s = pop(t);
    noPawn[s] = queen(W & ~bit(s), n);
  }
  if (n >= 0) noKnight = queen(W, -1);
  vector<u32> first;
  for (int i = 0; i < 1 << 18; i++) {
    if (S.w[i] != BAD) S.cw[i] = CNO;
    if (S.b[i] != BAD) S.cb[i] = CNO;
    x.in[i] = 255;
    if (S.b[i] >= BAD) continue;
    const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
    int in = 0;
    double sum = 0;
    bool any = false;
    auto see = [&](u16 v) {
      if (v < CBAD) sum += lin[v], any = true;
    };
    for (u64 t = KA[bk]; t;) {
      const int s = pop(t);
      if (s == q) continue;
      if (has(W, s))
        see(noPawn[s].t->cw[qat(wk, s, q) ^ noPawn[s].flip]);
      else if (s == n)
        see(noKnight.t->cw[qat(wk, s, q) ^ noKnight.flip]);
      else if (S.w[qat(wk, s, q)] != BAD)
        in++;
    }
    x.sum[i] = sum;
    if (in)
      x.in[i] = in;
    else {
      S.cb[i] = any ? enc(sum) : 0;
      first.push_back(i);
    }
  }
  settleCosts(
      S, x, first,
      [&](int i, auto go) {
        const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
        for (u64 t = KA[bk]; t;) go(qat(wk, pop(t), q));
      },
      [&](int i, auto go) {
        const int wk = i >> 12, bk = i >> 6 & 63, q = i & 63;
        for (u64 t = KA[wk]; t;) go(qat(pop(t), bk, q));
        for (u64 t = queenA(q, fix | bit(wk) | bit(bk)) & ~(fix | bit(wk) | bit(bk)); t;) go(qat(wk, bk, pop(t)));
      });
}
static inline u16 costW(const Ref& r, u64 W, bool N, int wk, int bk, int n) {
  return r.t ? r.t->cw[at(N, wk, bk, n) ^ r.flip] : has(pawnsW(W) | KA[wk] | (N ? NA[n] : 0), bk) ? CBAD : CNO;
}
static inline u16 costB(const Ref& r, u64 B, bool N, int wk, int bk, int n) {
  return r.t ? r.t->cb[at(N, wk, bk, n) ^ r.flip] : has(pawnsB(B) | KA[bk], wk) ? CBAD : CNO;
}
static u16 costPromotes(u64 W, u64 B, bool N, int wk, int bk, int n, int from, int s) {
  const bool M = N && s != n;
  if (has(pawnsW(W) | (M ? NA[n] : 0) | KA[wk], bk)) return CBAD;
  const u64 C = B & ~bit(from);
  const Ref t = find(W, C, M);
  u16 best = CNO;
  if (has(KA[wk], s)) {
    const u16 v = costB(t, C, M, s, bk, n);
    if (v < CBAD) best = min(best, v);
  }
  if (M && has(NA[n], s)) {
    const u16 v = costB(t, C, M, wk, bk, s);
    if (v < CBAD) best = min(best, v);
  }
  return best < CBAD ? add(ONE, best) : CNO;
}
static u16 costQueened(u64 W, int n, int wk, int bk, int q) {
  double sum = 0;
  bool any = false, lost = false;
  const bool taken = eachAnswer(W, n, wk, bk, q, [&](auto* t, int i) {
    const u16 v = t ? t->cw[i] : CNO;
    if (v == CNO)
      lost = true;
    else if (v != CBAD)
      sum += lin[v], any = true;
  });
  if (taken) return lost ? CNO : any ? enc(sum) : 0;
  const QRef r = queen(W, n);
  return r.t->cb[qat(wk, bk, q) ^ r.flip];
}
static void costTable(Table& S, CScratch& x) {
  const u64 W = S.W, B = S.B, bpa = pawnsB(B);
  const bool N = S.N;
  const int size = N ? 1 << 18 : 1 << 12;
  S.cw.assign(size, CBAD);
  S.cb.assign(size, CBAD);
  setPrices(x, &S, size);
  auto link = [&](vector<Way> v) {
    for (auto& y : v) {
      y.t = find(y.W, y.B, N);
      for (auto& e : y.passing) y.p.push_back(find(e.first, e.second, N));
    }
    return v;
  };
  const auto ww = link(waysW(W, B)), wb = link(waysB(W, B));
  vector<u32> first;
  Ref takeB[64], takeW[64], noKnight = N ? find(W, B, false) : Ref{};
  for (u64 t = B; t;) {
    int s = pop(t);
    takeB[s] = find(W, B & ~bit(s), N);
  }
  for (u64 t = W; t;) {
    int s = pop(t);
    takeW[s] = find(W & ~bit(s), B, N);
  }
  for (int i = 0; i < size; i++) {
    if (S.w[i] != BAD) S.cw[i] = CNO;
    if (S.b[i] != BAD) S.cb[i] = CNO;
    x.in[i] = 255;
    const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : -1;
    const u64 occ = bit(wk) | bit(bk) | (N ? bit(n) : 0);
    if (S.b[i] < BAD) {
      int in = 0;
      double sum = 0;
      bool any = false, lost = false;
      auto see = [&](u16 v) {
        if (v == CNO)
          lost = true;
        else if (v != CBAD)
          sum += lin[v], any = true;
      };
      for (u64 t = KA[bk] & ~B; t;) {
        const int s = pop(t);
        if (has(W, s))
          see(costW(takeW[s], W & ~bit(s), N, wk, s, n));
        else if (s == n)
          see(costW(noKnight, W, false, wk, s, -1));
        else if (S.w[at(N, wk, s, n)] != BAD)
          in++;
      }
      for (auto& y : wb)
        if (!has(occ, y.to) && (y.mid < 0 || !has(occ, y.mid))) {
          u16 v = costW(y.t, y.W, N, wk, bk, n);
          if (v != CBAD)
            for (size_t e = 0; e < y.p.size(); e++) {
              const u16 u = costB(y.p[e], y.passing[e].second, N, wk, bk, n);
              if (u < CBAD) v = min(v, add(ONE, u));
            }
          see(v);
        }
      for (u64 t = B; t;) {
        const int b = pop(t);
        if (N && has(BPA[b], n))
          see(b < 16 ? costPromotes(W, B, N, wk, bk, n, b, n) : costW(find(W, (B & ~bit(b)) | bit(n), false), W, false, wk, bk, -1));
        if (b < 16 && !has(occ, b - 8)) see(costPromotes(W, B, N, wk, bk, n, b, b - 8));
      }
      x.sum[i] = sum;
      if (lost) continue;
      if (in)
        x.in[i] = in;
      else {
        S.cb[i] = any ? enc(sum) : 0;
        first.push_back(i);
      }
    }
    if (S.w[i] < BAD) {
      u16 best = CNO;
      auto see = [&](u16 v) {
        if (v < CBAD) best = min(best, v);
      };
      for (u64 t = KA[wk] & B; t;) {
        const int s = pop(t);
        see(costB(takeB[s], B & ~bit(s), N, s, bk, n));
      }
      if (N)
        for (u64 t = NA[n] & B; t;) {
          const int s = pop(t);
          see(costB(takeB[s], B & ~bit(s), N, wk, bk, s));
        }
      for (auto& y : ww)
        if (!has(occ, y.to) && (y.mid < 0 || !has(occ, y.mid))) {
          u16 v = costB(y.t, y.B, N, wk, bk, n);
          if (v >= CBAD) continue;
          if (!y.p.empty()) {
            double sum = v ? lin[v] : 0;
            bool lost = false;
            for (size_t e = 0; e < y.p.size(); e++) {
              const u16 u = costW(y.p[e], y.passing[e].first, N, wk, bk, n);
              if (u == CNO)
                lost = true;
              else if (u != CBAD)
                sum += lin[u];
            }
            if (lost) continue;
            v = enc(sum);
          }
          see(v);
        }
      if (!B && !has(bpa, wk) && (!N || has(posts, n)))
        for (u64 t = front(W) >> 48 << 48; t;) {
          const int s = pop(t);
          if (!has(occ, s + 8)) see(costQueened(W & ~bit(s), n, wk, bk, s + 8));
        }
      if (best < CBAD) {
        const u16 v = add(x.price[i], best);
        S.cw[i] = v;
        x.todo[v].push_back(i);
        x.low = min(x.low, (int)v);
      }
    }
  }
  settleCosts(
      S, x, first,
      [&](int i, auto go) {
        const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : 0;
        for (u64 t = KA[bk]; t;) go(at(N, wk, pop(t), n));
      },
      [&](int i, auto go) {
        const int wk = N ? i >> 12 : i >> 6, bk = N ? i >> 6 & 63 : i & 63, n = N ? i & 63 : 0;
        for (u64 t = KA[wk]; t;) go(at(N, pop(t), bk, n));
        if (N)
          for (u64 t = NA[n]; t;) go(at(N, wk, bk, pop(t)));
      });
}
static void allCosts() {
  static vector<unique_ptr<CScratch>> xs;
  if (xs.empty()) {
    for (int v = 1; v < 65536; v++) lin[v] = exp2(v / 512. - 40);
    ONE = enc(1);
    for (int t = 0; t < THREADS; t++) xs.emplace_back(new CScratch);
  }
  for (int pass = 0; pass < 4; pass++) {
    vector<Queen*> l;
    for (auto& q : queens)
      if (q.used && cnt(q.W) + (q.n >= 0) == pass) l.push_back(&q);
    parallel(l.size(), [&](size_t i, int t) { costQueen(*l[i], *xs[t]); });
  }
  map<int, vector<Table*>, greater<int>> layers;
  for (auto& p : tables) layers[p.second->late].push_back(p.second.get());
  for (auto& l : layers) {
    sort(l.second.begin(), l.second.end(), [](Table* a, Table* b) { return a->N > b->N; });
    parallel(l.second.size(), [&](size_t i, int t) { costTable(*l.second[i], *xs[t]); });
  }
}
/* ---- what the tables say about a position ---- */
static inline u16 costAt(const vector<u16>& v, int i) { return v.empty() ? 0 : v[i]; } // (empty: no costs worked out yet)
struct Say {
  u8 need;
  u16 cost;
}; // moves until mate at most; cost
static Say sayB(const Men& m) {
  if (m.extra >= 0) return {NO, CNO};
  if (m.q >= 0) {
    if (m.B || !queenKnown(m.W, m.n).t) return {NO, CNO};
    return {queened(m.W, m.n, m.wk, m.bk, m.q), queenKnown(m.W, m.n).t->cb.empty() ? (u16)0 : costQueened(m.W, m.n, m.wk, m.bk, m.q)};
  }
  if (!m.W) return {NO, CNO};
  const Ref r = find(m.W, m.B, m.n >= 0);
  if (!r.t) return {NO, CNO};
  const int i = at(m.n >= 0, m.wk, m.bk, m.n) ^ r.flip;
  return {r.t->b[i], costAt(r.t->cb, i)};
}
static Say sayW(const Position& p, const Men& m) {
  Say best = {NO, CNO};
  if (m.extra < 0) {
    if (m.q >= 0) {
      if (m.B) return best;
      const QRef r = queenKnown(m.W, m.n);
      if (!r.t) return best;
      const int i = qat(m.wk, m.bk, m.q) ^ r.flip;
      return {r.t->w[i], costAt(r.t->cw, i)};
    }
    if (!m.W) return best;
    const Ref r = find(m.W, m.B, m.n >= 0);
    if (r.t) {
      const int i = at(m.n >= 0, m.wk, m.bk, m.n) ^ r.flip;
      best = {r.t->w[i], costAt(r.t->cw, i)};
    }
    if (p.jumped < 0) return best;
  }
  vector<Move> t;
  tries(p, t);
  Position q;
  for (auto& x : t)
    if ((x.passed >= 0 || turned(x.goal) == m.extra) && result(p, x, q)) {
      const Say v = sayB(menOf(q));
      if (v.need < BAD) {
        best.need = min<int>(best.need, v.need + 1);
        if (v.cost < CBAD) best.cost = min(best.cost, add(ONE, v.cost));
      }
    }
  return best;
}
static const void* tableOf(const Men& m, int& i) {
  if (m.extra >= 0) return nullptr;
  if (m.q >= 0) {
    const QRef r = queenKnown(m.W, m.n);
    i = qat(m.wk, m.bk, m.q) ^ r.flip;
    return r.t;
  }
  const Ref r = find(m.W, m.B, m.n >= 0);
  i = at(m.n >= 0, m.wk, m.bk, m.n) ^ r.flip;
  return r.t;
}
/* from numbers to places */
struct Index {
  vector<u64> k;
  vector<u32> v;
  size_t n = 0, mask;
  Index(size_t c = 1 << 20) : k(c, ~0ull), v(c), mask(c - 1) {}
  static size_t mix(u64 x) {
    x ^= x >> 31;
    x *= 0x9E3779B97F4A7C15ull;
    return x ^ x >> 29;
  }
  int get(u64 x) const {
    for (size_t i = mix(x) & mask; k[i] != ~0ull; i = (i + 1) & mask)
      if (k[i] == x) return v[i];
    return -1;
  }
  void raw(u64 x, u32 y) {
    size_t i = mix(x) & mask;
    while (k[i] != ~0ull) i = (i + 1) & mask;
    k[i] = x;
    v[i] = y;
  }
  void put(u64 x, u32 y) {
    if (++n * 2 > mask) {
      Index t((mask + 1) * 2);
      for (size_t i = 0; i <= mask; i++)
        if (k[i] != ~0ull) t.raw(k[i], v[i]);
      t.n = n;
      *this = std::move(t);
    }
    raw(x, y);
  }
};
struct Line {
  u64 code;
  u8 play, rest;
  bool done;
};
struct Book {
  vector<Line> line;
  vector<u32> first, next;
  int most() const {
    int m = 0;
    for (auto& l : line) m = max(m, (int)l.rest);
    return m + 1;
  }
};
/* Settles position after position, together with how long it takes: `limit` is how many moves may still follow. */
struct Writer {
  vector<Line> line;
  Index index;
  mt19937_64 rng;
  double noise;
  size_t cap;
  bool full = false;
  Writer(u64 seed, double noise, size_t cap) : rng(seed), noise(noise), cap(cap) {}
  bool done(int i, int limit) const { return line[i].done && line[i].rest <= limit; }
  int settle(const Position& p0, int limit) {
    const u64 c = name(p0);
    int me = index.get(c);
    if (me >= 0) {
      if (done(me, limit)) return me;
    } else {
      me = line.size();
      if (line.size() > cap) full = true;
      index.put(c, me);
      line.push_back({c, 0, 0, false});
    }
    if (full) return -1;
    const Position p = decode(c, SIDE);
    const Men mp = menOf(p);
    vector<Move> t;
    tries(p, t);
    Position q;
    struct Cand {
      double cost;
      int i;
      Position q;
    };
    vector<Cand> l;
    for (size_t i = 0; i < t.size(); i++) {
      if ((mp.extra >= 0 && turned(t[i].goal) != mp.extra) || (t[i].man != p.at[t[i].start] && (t[i].man & 7) != WQ)) continue;
      if (!result(p, t[i], q)) continue;
      const Say v = sayB(menOf(q));
      if (v.need > limit || v.cost >= CBAD) continue;
      l.push_back({v.cost ? lin[v.cost] : 0, (int)i, q});
    }
    sort(l.begin(), l.end(), [](const Cand& a, const Cand& b) { return a.cost < b.cost; });
    double low = 1e300;
    int pick = -1;
    vector<Position> ans, best;
    int looked = 0;
    for (auto& y : l) {
      if (looked >= 5) break;
      moves(y.q, ans);
      if (ans.empty()) {
        if (!inCheck(y.q.at, SIDE ^ 8)) continue;
        pick = y.i;
        best.clear();
        break;
      }
      double cost = 0;
      bool ok = true;
      for (auto& a : ans) {
        const int j = index.get(name(a));
        if (j >= 0 && done(j, limit - 1)) continue;
        const Say v = sayW(a, menOf(a));
        if (v.need > limit || v.cost >= CBAD) {
          ok = false;
          break;
        }
        cost += lin[v.cost];
      }
      if (!ok) continue;
      looked++;
      cost *= 1 + noise * (rng() % 1000) / 1000;
      if (cost < low) {
        low = cost;
        pick = y.i;
        best = ans;
      }
      if (cost == 0) break;
    }
    if (pick < 0) {
      fprintf(stderr, "no move: %s, limit %d, need %d\n", toFen(p).c_str(), limit, sayW(p, mp).need);
      full = true;
      return -1;
    }
    int rest = 0;
    for (auto& a : best) {
      const int j = settle(a, limit - 1);
      if (j < 0) return -1;
      if (done(me, limit)) return me;
      rest = max(rest, line[j].rest + 1);
    }
    line[me].play = pick;
    line[me].rest = rest;
    line[me].done = true;
    return me;
  }
};
/* In the order in which Lean finds the positions, without what isn't needed any more */
static Book tidy(const Writer& w, const vector<Position>& starts) {
  Book b;
  vector<int> place(w.line.size(), -1);
  vector<u32> order;
  auto add = [&](int i) {
    if (place[i] < 0) {
      place[i] = order.size();
      order.push_back(i);
    }
    return place[i];
  };
  for (auto& s : starts) add(w.index.get(name(s)));
  vector<Move> t;
  vector<Position> ans;
  Position q;
  for (size_t z = 0; z < order.size(); z++) {
    const Line l = w.line[order[z]];
    b.line.push_back(l);
    b.first.push_back(b.next.size());
    const Position p = decode(l.code, SIDE);
    tries(p, t);
    result(p, t[l.play], q);
    moves(q, ans);
    for (auto& a : ans) b.next.push_back(add(w.index.get(name(a))));
  }
  b.first.push_back(b.next.size());
  vector<u32> by(b.line.size());
  for (size_t z = 0; z < by.size(); z++) by[z] = z;
  sort(by.begin(), by.end(), [&](u32 x, u32 y) { return b.line[x].rest < b.line[y].rest; });
  for (u32 z : by) {
    int r = 0;
    for (u32 j = b.first[z]; j < b.first[z + 1]; j++) r = max(r, b.line[b.next[j]].rest + 1);
    b.line[z].rest = r;
  }
  return b;
}
static void learnPrices(const Book& b, size_t starts, double power) {
  prices.clear();
  vector<double> ways(b.line.size(), 0);
  for (size_t i = 0; i < starts; i++) ways[i] = 1;
  vector<u32> by(b.line.size());
  for (size_t z = 0; z < by.size(); z++) by[z] = z;
  sort(by.begin(), by.end(), [&](u32 x, u32 y) { return b.line[x].rest > b.line[y].rest; });
  for (u32 z : by)
    for (u32 j = b.first[z]; j < b.first[z + 1]; j++) ways[b.next[j]] += ways[z];
  for (size_t z = 0; z < b.line.size(); z++) {
    const Position p = decode(b.line[z].code, SIDE), m = mirrored(p);
    const u16 v = enc(exp2(-power * log2(max(1., ways[z]))));
    int i;
    for (auto& x : {p, m}) {
      const void* t = tableOf(menOf(x), i);
      if (t) prices[t].push_back({(u32)i, v});
    }
  }
}
static void save(const Book& b, const string& file) {
  FILE* f = fopen(file.c_str(), "wb");
  for (auto& l : b.line) {
    fputc(35 + l.play, f);
    fputc(35 + l.rest, f);
  }
  fclose(f);
}
static void say(const Book& b, const char* how, double secs) {
  map<int, long> men;
  for (auto& l : b.line) {
    const Men m = menOf(decode(l.code, SIDE));
    men[m.q >= 0 ? 0 : 2 + (m.n >= 0) + cnt(m.W) + cnt(m.B)]++;
  }
  printf("%6.1fs %s %zu lines, mate in at most %d:", secs, how, b.line.size(), b.most());
  for (auto& m : men)
    if (m.first)
      printf("  %d men %ld", m.first, m.second);
    else
      printf("  queen %ld", m.second);
  printf("\n");
  fflush(stdout);
}
