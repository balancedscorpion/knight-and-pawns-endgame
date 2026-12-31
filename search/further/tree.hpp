/* From the complete search to a list for Lean: positions with White to move, a move for each, and every answer is in the list again, or the simple solver (the one in Lean) knows that White wins. */
#pragma once
#include "search.hpp"
#include "knights.hpp"
#include <mutex>
#include <set>
#include <cctype>
namespace rules {
#include "../rules.hpp"
}
using rules::Position;
struct View { Key m{0, 0, 0, false, false}; int K = 0, k = 0, X = 0, x = -1, xt = 0; bool ok = true; };
static View view(const Position& p) {
  View v; int q = -1, n = -1; for (int s = 0; s < 64; s++) switch (p.at[s]) { case 0: break; case rules::WK: v.K = s; break; case rules::BK: v.k = s; break; case rules::WP: v.m.W |= bit(s); break; case rules::BP: v.m.B |= bit(s); break;
    case rules::WQ: if (q >= 0) v.ok = false; q = s; break; case rules::WN: if (n >= 0) v.ok = false; n = s; break; case rules::WR: case rules::WB: v.ok = false; break;
    default: if (v.x >= 0) v.ok = false; v.x = s; v.xt = p.at[s] == rules::BQ ? 0 : p.at[s] == rules::BR ? 1 : p.at[s] == rules::BB ? 2 : 3; }
  if (q >= 0) { v.m.q = true; v.X = q; if (n >= 0) v.m.S = bit(n); } else if (n >= 0) v.X = n; else { v.X = v.K; v.m.l = true; }
  return v; }
/* a position with White to move as a number: at most two white pawns or queens, one knight, three black pawns or new men */
static u64 pack(const Position& p) { u64 K = 0, k = 0, w = 0, b = 0, n = 0; static const int T[16] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 0}; for (int s = 0; s < 64; s++) switch (p.at[s]) { case 0: break; case rules::WK: K = s; break; case rules::BK: k = s; break; case rules::WP: w = w * 113 + s - 7; break; case rules::WQ: w = w * 113 + 49 + s; break; case rules::WN: n = s + 1; break; case rules::BP: b = b * 305 + s - 7; break; default: b = b * 305 + 49 + 64 * T[p.at[s]] + s; }
  return K + 64 * (k + 64 * (n + 65 * (w + 12769 * (b + 28372625ull * (p.jumped < 0 ? 0 : 1 + p.jumped % 8))))); }
static Position unpack(u64 c) { static const int8_t T[4] = {rules::BQ, rules::BR, rules::BB, rules::BN}; Position p; memset(p.at, 0, 64); p.turn = 0; p.at[c % 64] = rules::WK; c /= 64; p.at[c % 64] = rules::BK; c /= 64; if (c % 65) p.at[c % 65 - 1] = rules::WN; c /= 65; for (int w = c % 12769; w; w /= 113) { const int x = w % 113; if (x < 49) p.at[x + 7] = rules::WP; else p.at[x - 49] = rules::WQ; } c /= 12769; for (int b = c % 28372625; b; b /= 305) { const int x = b % 305; if (x < 49) p.at[x + 7] = rules::BP; else p.at[(x - 49) % 64] = T[(x - 49) / 64]; } c /= 28372625; p.jumped = c ? 40 + c - 1 : -1; return p; }
/* what a man may do; moves that take or that move a pawn start the clock again */
static inline bool freshMove(const Position& p, const rules::Move& m) { return (p.at[m.start] & 7) == rules::WP || p.at[m.goal]; }
struct Tree {
  Third& F; Third M; /* everything we know, and what Lean's solver knows */
  Tree(Third& f) : F(f) {}
  struct Slot { once_flag once; unique_ptr<Rec> r; }; mutex lock; unordered_map<Key, unique_ptr<Slot>, Hash> recs; atomic<long> solved{0};
  /* without a third man: a table of its own, or the bit of White's king's square in the table with a knight */
  static Key where(const Third& F, Key m) { if (m.l && !F.find(m)) m.l = false; return m; }
  const Rec* rec(const Key& m0) { const Key m = where(F, m0);
    Slot* s; { lock_guard<mutex> g(lock); auto& p = recs[m]; if (!p) p = make_unique<Slot>(); s = p.get(); }
    call_once(s->once, [&] { const Table* t = F.find(m); if (!t || t->b.empty()) return; s->r = make_unique<Rec>(); Table c{m, t->prog, 0, {}, {}}; const Third& own = m.q && m.S && !F.sub.empty() ? *F.sub[__builtin_ctzll(m.S)] : F; own.solve(c, s->r.get(), t); solved++;
      if ((!t->w.empty() && c.w != t->w) || c.b != t->b) fprintf(stderr, "the rounds don't fit: %llx %llx %llx %d\n", (unsigned long long)m.W, (unsigned long long)m.B, (unsigned long long)m.S, m.q); });
    return s->r.get(); }
  static int place(const View& v) { return 64 * at(v.K, v.k) + v.X; }
  /* The solver in Lean, with its rules. Everything without a standing knight is solved at once, the rest when somebody asks. */
  unique_ptr<Third> part[64]; mutex pm[64]; atomic<long> asked{0};
  string rules_ = ""; /* t: a pawn may take the knight, g: a queen may be exchanged */
  void prepare(const Key& root, int most, const vector<int>& posts, int threads) {
    M.opt.EP = M.opt.EP2 = false; M.opt.FIGHT = 0; M.opt.HOPEW = 0; M.opt.TAKES = rules_.find('t') != string::npos; M.opt.GONE = rules_.find('g') != string::npos; M.opt.LIMIT = 24; M.P.waitFrom = 9; M.P.high = 7; M.P.queenMax = most; M.P.posts = posts; M.P.guard = 0;
    vector<Key> from{root}; for (auto& p : F.all) if (p.first.q && !p.first.S) from.push_back(p.first); M.enumerate(from); map<int, vector<Table*>, greater<int>> L; for (auto& p : M.all) { const Key& m = p.first; const int stage = 10 - 2 * cnt(m.W) + (m.q ? 0 : 1); /* queen and j pawns, then a king or a knight and j + 1 pawns */ L[(M.opt.GONE ? 100000 * (m.q ? 10 - 2 * cnt(m.W) : 11 - 2 * cnt(m.W)) : 0) + p.second->prog].push_back(p.second.get()); (void)stage; }
    for (auto& l : L) { atomic<size_t> next{0}; auto& v = l.second; auto work = [&] { for (size_t i; (i = next++) < v.size();) M.solve(*v[i]); }; vector<thread> ts; for (int t = 1; t < threads && (int)v.size() > t; t++) ts.emplace_back(work); work(); for (auto& t : ts) t.join(); }
    for (int n = 0; n < 64; n++) { part[n] = make_unique<Third>(); part[n]->opt = M.opt; part[n]->P = M.P; part[n]->base = &M; } }
  const Table* solved_(const Key& m) { if (!m.q || !m.S) return M.find(m); auto i = M.all.find(m); if (i != M.all.end()) return i->second.get(); const int n = __builtin_ctzll(m.S); lock_guard<mutex> g(pm[n]); Third& T = *part[n]; auto j = T.all.find(m); if (j != T.all.end()) return j->second.get();
    const size_t before = T.all.size(); vector<Key> todo{m}; vector<Table*> fresh; while (!todo.empty()) { const Key k = todo.back(); todo.pop_back(); if (!k.S || (!k.W && !k.q)) continue; auto& p = T.all[k]; if (p) continue; p.reset(new Table{k, Third::progress(k), 0, {}, {}}); fresh.push_back(p.get()); T.next(k, [&](const Key& x) { todo.push_back(x); }); }
    sort(fresh.begin(), fresh.end(), [](Table* a, Table* b) { return a->prog > b->prog; }); for (Table* t : fresh) T.solve(*t); asked += T.all.size() - before; return T.all.find(m)->second.get(); }
  bool simple(const View& v, bool black) { if (!v.ok || v.x >= 0) return false; Key m = v.m; if (!M.opt.TAKES || !M.all.count(m)) m.l = false; const Table* t = solved_(m); if (!t || t->w.empty()) return false; return has((black ? t->b : t->w)[at(v.K, v.k)], v.X); }
  /* Black to move: in how many rounds does White win? -1: not known */
  int needB(const Position& q, const View& v) { if (!v.ok || v.x >= 0) return -1; const Rec* r = rec(v.m); if (!r) return -1; const int n = r->b[place(v)]; return n == 255 ? -1 : n; }
  /* the small knight endings: exact */ static bool isSmall(const View& v) { return v.ok && v.x >= 0 && v.xt == 3 && !v.m.B && kn::applies(v.m.q ? (v.m.S ? __builtin_ctzll(v.m.S) : -1) : v.m.l ? -1 : v.X, v.m.q ? v.X : -1, v.m.W, v.m.B); }
  static int small(const View& v) { if (!isSmall(v)) return -1; const int n = kn::need(v.K, v.k, v.m.q ? (v.m.S ? __builtin_ctzll(v.m.S) : -1) : v.m.l ? -1 : v.X, v.m.q ? v.X : -1, v.m.W, v.m.B, v.x); return n > 23 ? -1 : n; }
  /* White's move to q is one of the exact table */ bool goodSmall(const Position& q, int need, bool fresh) { if (!isSmall(view(q))) return false; vector<rules::Move> t; rules::tries(q, t); Position r; bool any = false; for (auto& m : t) if (rules::result(q, m, r)) { any = true; const int n = small(view(r)); if (n < 0 || (!fresh && !freshMove(q, m) && n >= need)) return false; } return any || rules::inCheck(q.at, 8); }
  /* After a move that takes something or that a pawn makes: is every answer known to lose? (The solver forgets that taking the standing knight is a move, too.) */
  bool goodFresh(const Position& q) { const View z = view(q); if (!z.ok) return false; if (simple(z, true)) return true; if (z.x < 0 ? needB(q, z) >= 0 : goodSmall(q, 0, true)) return true; if (q.jumped >= 0) return false; vector<rules::Move> t; rules::tries(q, t); Position r; bool any = false; for (auto& m : t) if (rules::result(q, m, r)) { any = true; const View y = view(r); if (!y.ok) return false; if (simple(y, false)) continue; int n; if (y.x >= 0) n = small(y); else { const Rec* c = rec(y.m); n = c && c->w[place(y)] != 255 ? c->w[place(y)] : -1; } if (n < 0) return false; } return any || rules::inCheck(q.at, 8); }
  int needW(const Position& p, const View& v, int depth) { if (!v.ok) return -1; if (v.x >= 0) { const int n = small(v); return n >= 0 ? n : fight(p, depth); } const Rec* r = rec(v.m); const int n = r ? r->w[place(v)] : 255; if (n != 255) return n; return p.jumped >= 0 && passing(p) ? 0 : -1; }
  bool passing(const Position& p) { vector<rules::Move> t; rules::tries(p, t); Position q; for (auto& m : t) if (m.passed >= 0 && rules::result(p, m, q)) { const View v = view(q); if (simple(v, true) || needB(q, v) >= 0) return true; } return false; }
  /* Black has a new man, White to move: how many checks until he is taken or it is mate? */
  int fight(const Position& p, int depth) {
    vector<rules::Move> t; rules::tries(p, t); Position q; vector<pair<Position, bool>> next; for (auto& m : t) if (rules::result(p, m, q)) { const View v = view(q); if (v.ok && v.x < 0 && (simple(v, true) || needB(q, v) >= 0)) return 0; if (freshMove(p, m) && goodFresh(q)) return 0; next.push_back({q, freshMove(p, m)}); }
    for (int d = 1; d <= depth; d++) for (auto& [q, fresh] : next) if (view(q).ok && rules::inCheck(q.at, 8) && forced(q, d, fresh)) return fresh ? 0 : d;
    return -1; }
  /* fresh: the check itself starts the clock again */ bool forced(const Position& q, int d, bool fresh) { vector<rules::Move> t; rules::tries(q, t); Position r; for (auto& m : t) if (rules::result(q, m, r)) { const View v = view(r); const int n = needW(r, v, d - 1); if (n < 0 || (!fresh && v.x >= 0 && n >= d && !freshMove(q, m))) return false; } return true; }
};
