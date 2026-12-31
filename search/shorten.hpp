/* Makes the list for a win shorter. It takes finished lists, finds every move that stays inside them, and then chooses again and again:
   a position that many ways lead to is cheap, one that only a few ways lead to is expensive. The longest way to mate never gets longer than `limit` moves. */
#pragma once
#include "book.hpp"
struct Graph {
  Index index;
  vector<u64> code;
  vector<float> rank;
  vector<u8> play; // play: the move the lists had (255: none)
  vector<u64> first;
  vector<u32> data; // the usable moves of each position: number of answers << 8 | place of the move, then the answers
  vector<u32> starts;
  /* a list as it is in the text, read the way Lean reads it */
  vector<u32> last; // the positions of the list read last: the first round begins there
  void read(const vector<Position>& st, const string& text, bool final) { // final: the list to begin with, its own numbers count
    vector<u64> c;
    Index mine;
    auto put = [&](const Position& p) {
      const u64 x = name(p);
      if (mine.get(x) < 0) {
        mine.put(x, c.size());
        c.push_back(x);
      }
    };
    for (auto& p : st) put(p);
    if (starts.empty())
      for (u64 x : c) {
        index.put(x, code.size());
        starts.push_back(code.size());
        code.push_back(x);
        rank.push_back(1e9);
        play.push_back(255);
      }
    for (size_t b = 0; b * 2 < text.size() && b < c.size();) {
      const size_t e = min(c.size(), min(text.size() / 2, b + 200000));
      vector<vector<u64>> out(e - b);
      parallel((e - b + 999) / 1000, [&](size_t k, int) {
        vector<Move> t;
        vector<Position> ans;
        Position q;
        for (size_t i = b + k * 1000; i < min(e, b + (k + 1) * 1000); i++) {
          tries(decode(c[i], SIDE), t);
          if (result(decode(c[i], SIDE), t[(u8)text[2 * i] - 35], q)) {
            moves(q, ans);
            for (auto& a : ans) out[i - b].push_back(name(a));
          }
        }
      });
      for (auto& l : out)
        for (u64 x : l)
          if (mine.get(x) < 0) {
            mine.put(x, c.size());
            c.push_back(x);
          }
      b = e;
    }
    last.clear();
    for (size_t i = 0; i < c.size(); i++) {
      const float r = (u8)text[2 * i + 1] - 35;
      int k = index.get(c[i]);
      if (k < 0) {
        k = code.size();
        index.put(c[i], k);
        code.push_back(c[i]);
        rank.push_back(1e9);
        play.push_back(255);
      }
      last.push_back(k);
      if (final || r < rank[k]) {
        rank[k] = r;
        play[k] = (u8)text[2 * i] - 35;
      }
    }
  }
  void link() {
    const size_t n = code.size(), part = 4096;
    vector<vector<u32>> out((n + part - 1) / part);
    vector<u32> len(n);
    parallel(out.size(), [&](size_t k, int) {
      vector<Move> t;
      vector<Position> ans;
      Position q;
      auto& o = out[k];
      vector<u32> l;
      for (size_t i = k * part; i < min(n, (k + 1) * part); i++) {
        const size_t from = o.size();
        const Position p = decode(code[i], SIDE);
        tries(p, t);
        for (size_t m = 0; m < t.size(); m++) {
          if ((t[m].man & 7) != (p.at[t[m].start] & 7) && (t[m].man & 7) != WQ) continue;
          if (!result(p, t[m], q)) continue;
          moves(q, ans);
          if (ans.empty() && !inCheck(q.at, SIDE ^ 8)) continue;
          l.clear();
          bool ok = true;
          for (auto& a : ans) {
            const int j = index.get(name(a));
            if (j < 0) {
              ok = false;
              break;
            }
            l.push_back(j);
          }
          if (!ok) continue;
          sort(l.begin(), l.end());
          l.erase(unique(l.begin(), l.end()), l.end());
          o.push_back(l.size() << 8 | m);
          o.insert(o.end(), l.begin(), l.end());
        }
        len[i] = o.size() - from;
      }
    });
    first.assign(n + 1, 0);
    for (size_t i = 0; i < n; i++) first[i + 1] = first[i] + len[i];
    data.reserve(first[n]);
    for (auto& o : out) {
      data.insert(data.end(), o.begin(), o.end());
      vector<u32>().swap(o);
    }
  }
  /* one round: returns the number of positions; pick, rest and rank are updated */
  vector<u32> pick, best;
  vector<float> cost, price;
  vector<u8> in;
  mt19937 rng{1};
  size_t round(double noise, double power, double slack, float limit) {
    const size_t n = code.size();
    if (price.empty()) {
      price.assign(n, 1);
      for (u32 i : last) price[i] = .001f;
    }
    cost.assign(n, 1e30f);
    vector<u32> by(n);
    {
      vector<u32> at(102, 0);
      auto bucket = [&](u32 i) { return (int)min(100.f, rank[i] * 2); };
      for (u32 i = 0; i < n; i++) at[bucket(i) + 1]++;
      for (int b = 0; b < 101; b++) at[b + 1] += at[b];
      for (u32 i = 0; i < n; i++) by[at[bucket(i)]++] = i;
    }
    stable_sort(by.begin(), by.end(), [&](u32 a, u32 b) { return rank[a] < rank[b]; });
    for (u32 i : by) {
      if (rank[i] > limit + .5) continue;
      float low = 1e30f;
      for (u64 e = first[i]; e < first[i + 1]; e += 1 + (data[e] >> 8)) {
        float s = 0;
        const u32 k = data[e] >> 8;
        for (u32 j = 1; j <= k; j++) {
          const u32 a = data[e + j];
          if (rank[a] > rank[i] - 1 + 1e-3f) {
            s = 1e30f;
            break;
          }
          s += cost[a];
        }
        low = min(low, s);
      }
      cost[i] = low >= 1e30f ? 1e30f : low + price[i];
    }
    pick.assign(n, ~0u);
    in.assign(n, 0);
    vector<u32> todo, order;
    vector<u32> st = starts;
    stable_sort(st.begin(), st.end(), [&](u32 a, u32 b) { return rank[a] > rank[b]; });
    for (u32 z : st) {
      if (in[z]) continue;
      in[z] = 1;
      todo.push_back(z);
      while (!todo.empty()) {
        const u32 i = todo.back();
        todo.pop_back();
        order.push_back(i);
        float low = 1e30f;
        u64 at = ~0ull;
        for (u64 e = first[i]; e < first[i + 1]; e += 1 + (data[e] >> 8)) {
          float s = 0;
          const u32 k = data[e] >> 8;
          for (u32 j = 1; j <= k; j++) {
            const u32 a = data[e + j];
            if (rank[a] > rank[i] - 1 + 1e-3f || cost[a] >= 1e30f) {
              s = 1e30f;
              break;
            }
            if (!in[a]) s += cost[a];
          }
          if (s >= 1e30f) continue;
          s *= 1 + noise * (rng() % 1024) / 1024;
          if (s < low) {
            low = s;
            at = e;
          }
        }
        if (at == ~0ull) {
          fprintf(stderr, "stuck\n");
          exit(1);
        }
        pick[i] = at - first[i];
        const u32 k = data[at] >> 8;
        for (u32 j = 1; j <= k; j++) {
          const u32 a = data[at + j];
          if (!in[a]) {
            in[a] = 1;
            todo.push_back(a);
          }
        }
      }
    }
    /* how long it really takes now (rest), how deep a position can come up (deep), and how many ways lead to it */
    stable_sort(order.begin(), order.end(), [&](u32 a, u32 b) { return rank[a] < rank[b]; });
    vector<float> rest(n, 0), deep(n, 0);
    vector<double> ways(n, 0);
    for (u32 i : order) {
      const u64 e = first[i] + pick[i];
      for (u32 j = 1; j <= data[e] >> 8; j++) rest[i] = max(rest[i], rest[data[e + j]] + 1);
    }
    for (u32 z : starts) ways[z] = 1;
    for (size_t o = order.size(); o--;) {
      const u32 i = order[o];
      const u64 e = first[i] + pick[i];
      for (u32 j = 1; j <= data[e] >> 8; j++) {
        const u32 a = data[e + j];
        ways[a] += ways[i];
        deep[a] = max(deep[a], deep[i] + 1);
      }
    }
    for (size_t i = 0; i < n; i++) price[i] = 1;
    for (u32 i : order) {
      price[i] = (float)pow(max(1., ways[i]), -power);
      rank[i] = (float)((1 - slack) * rest[i] + slack * (limit - deep[i]));
    }
    return order.size();
  }
  void write(const string& file) const {
    vector<int> place(code.size(), -1);
    vector<u32> order;
    auto add = [&](u32 i) {
      if (place[i] < 0) {
        place[i] = order.size();
        order.push_back(i);
      }
    };
    for (u32 z : starts) add(z);
    vector<Move> t;
    vector<Position> ans;
    Position q;
    vector<u8> out;
    for (size_t z = 0; z < order.size(); z++) {
      const u32 i = order[z];
      const u32 m = data[first[i] + best[i]] & 255;
      const Position p = decode(code[i], SIDE);
      tries(p, t);
      result(p, t[m], q);
      moves(q, ans);
      for (auto& a : ans) add(index.get(name(a)));
      out.push_back(35 + m);
      out.push_back(0);
    }
    vector<u32> by(order.size());
    vector<float> rest(code.size(), -1); /* rest again, for exactly this list */
    function<float(u32)> longest = [&](u32 i) -> float {
      if (rest[i] >= 0) return rest[i];
      float r = 0;
      const u64 e = first[i] + best[i];
      for (u32 j = 1; j <= data[e] >> 8; j++) r = max(r, longest(data[e + j]) + 1);
      return rest[i] = r;
    };
    for (size_t z = 0; z < order.size(); z++) out[2 * z + 1] = 35 + (u8)longest(order[z]);
    FILE* f = fopen(file.c_str(), "wb");
    fwrite(out.data(), 1, out.size(), f);
    fclose(f);
  }
};
static string slurp(const string& f) {
  FILE* h = fopen(f.c_str(), "rb");
  string s;
  if (!h) return s;
  char b[65536];
  for (size_t n; (n = fread(b, 1, sizeof b, h));) s.append(b, n);
  fclose(h);
  return s;
}
