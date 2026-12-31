/* One placement of the same pieces:  place "<FEN>" <name> [won | drawn | lost]
   White has a king, a knight or not, and up to two pawns, Black has a king and up to three pawns. Either side may be to move.
   Says whether the position is won, drawn or lost for White (unless you already say so), and writes the lists that prove it:
   <name>-white.txt for a win, <name>-black.txt for a loss, both for a draw. Then it prints the theorem for Lean. */
#include "hold.hpp"
/* The theorem for Lean, ready to be copied into Results/Examples.lean */
static void lean(const Position& p, const string& file, const string& verdict, int n) {
  const string name = file.substr(file.rfind('/') + 1), at = "include_str \"../lists/" + name;
  string rows;
  for (int r = 7; r >= 0; r--) {
    rows += r == 7 ? "  [ \"" : "    \"";
    for (int c = 0; c < 8; c++) rows += ".PNBRQK..pnbrqk."[p.at[8 * r + c]];
    rows += r ? "\",\n" : "\" ]\n";
  }
  const char* turn = p.turn ? "black" : "white";
  if (p.jumped < 0)
    printf("\ndef %s : Position := .ofRows .%s\n%s\n", name.c_str(), turn, rows.c_str());
  else /* a pawn has just jumped over this square and can be taken in passing */
    printf("\ndef %s : Position := { Position.ofRows .%s\n%s  with jumped := some %d }\n\n", name.c_str(), turn, rows.c_str(), p.jumped);
  if (verdict == "drawn")
    printf("theorem %s_drawn : Drawn %s :=\n  drawn_of_texts (white := %s-white.txt\") (black := %s-black.txt\")\n    (by native_decide) "
           "(by native_decide)\n",
           name.c_str(), name.c_str(), at.c_str(), at.c_str());
  else {
    const char* side = verdict == "won" ? "white" : "black";
    printf("theorem %s_%s_wins : Forces .%s %d %s :=\n  forces_of_text (n := %d) (text := %s-%s.txt\") (by native_decide)\n", name.c_str(),
           side, side, 2 * n + 2, name.c_str(), n, at.c_str(), side);
  }
}
int main(int argc, char** argv) {
  auto t0 = chrono::steady_clock::now();
  auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (argc < 3) return 1;
  prepare();
  sets::init();
  const Position start = fromFen(argv[1]);
  const string file = argv[2];
  sets::Solver none;
  const auto c = Holder(8, none, 1).count(start);
  const int turn = start.turn;
  if (c.extra >= 0 || cnt(c.W) > 2 || cnt(c.B) > 3) {
    printf("not these pieces\n");
    return 1;
  }
  const string known = argc > 3 ? argv[3] : "";
  sets::Solver s[4];
  const int mode[4] = {sets::WON, sets::NOT_LOST, sets::NOT_WON, sets::LOST};
  vector<thread> ts;
  for (int m = 0; m < 4; m++)
    if (known == "" || (known == "drawn" && (m == 1 || m == 2))) {
      s[m].mode = mode[m];
      s[m].winsOnly = m == 0 || m == 2;
      ts.emplace_back([&, m] { s[m].run(c.W, c.B, c.n >= 0, 1); });
    }
  for (auto& t : ts) t.join();
  const int i = sets::at(c.K, c.k);
  const bool N = c.n >= 0;
  auto in = [&](int m, int what) {
    if (known != "") return known == "won" ? m == 0 : known == "lost" ? m == 3 : false;
    const sets::Slice* t = s[m].find(c.W, c.B, N);
    const auto& v = what == 0 ? t->ww : what == 1 ? t->wl : what == 2 ? t->bl : t->bw;
    return N ? has(v[i], c.n) : sets::lone(v, c.K, c.k);
  };
  const bool won = in(0, turn ? 2 : 0), lost = in(3, turn ? 3 : 1), holdW = !in(1, turn ? 3 : 1), holdB = !in(2, turn ? 2 : 0);
  const char* verdict = won ? "won" : lost ? "lost" : holdW && holdB ? "drawn" : holdW ? "won or drawn" : holdB ? "drawn or lost" : "open";
  printf("%s: %s for White, %.1fs\n", argv[1], verdict, secs());
  fflush(stdout);
  auto startsOf = [&](int side) {
    vector<Position> l;
    if (turn == side)
      l.push_back(start);
    else
      moves(start, l);
    return l;
  };
  if (won || lost) {
    SIDE = won ? 0 : 8;
    const vector<Position> starts = startsOf(SIDE);
    size_t best = ~0ull;
    int longest = 0;
    vector<Table> from;
    for (auto& p : starts) {
      const Men m = menOf(p);
      if (m.extra < 0)
        from.push_back({m.W, m.B, m.n >= 0, 0, {}, {}, {}, {}});
      else {
        vector<Move> t;
        tries(p, t);
        Position q;
        for (auto& x : t)
          if (turned(x.goal) == m.extra && result(p, x, q)) {
            const Men z = menOf(q);
            from.push_back({z.W, z.B, z.n >= 0, 0, {}, {}, {}, {}});
          }
      }
    }
    for (int way = 0; way < 2; way++) {
      if (way) mayStep = [](u64, u64) { return true; }, onlyFront = false;
      tables.clear();
      for (auto& f : from) f.late = 0;
      solveAll(from);
      int most = 0;
      for (auto& p : starts) most = max(most, (int)sayW(p, menOf(p)).need);
      printf("%zu tables, %s moves at most, %.1fs\n", tables.size(), most >= BAD ? "no win in" : to_string(most).c_str(), secs());
      fflush(stdout);
      if (most >= BAD) continue;
      for (int r = 0; r < 4; r++) {
        allCosts();
        Writer w(r + 1, r ? .02 : 0, 20000000);
        bool ok = true;
        for (auto& p : starts) ok = ok && w.settle(p, max(most, 49)) >= 0;
        if (!ok) return 1;
        const Book b = tidy(w, starts);
        say(b, ("round " + to_string(r + 1)).c_str(), secs());
        if (b.most() > 90) {
          printf("too long for a list\n");
          return 1;
        }
        if (b.line.size() < best) {
          best = b.line.size();
          longest = b.most() - 1;
          save(b, file + (SIDE ? "-black.txt" : "-white.txt"));
        }
        learnPrices(b, starts.size(), 1);
      }
      lean(start, file, verdict, max(longest, 49));
      return 0;
    }
    printf("the simple rules for the winning side aren't enough here\n");
    return 1;
  }
  for (int side : {0, 8})
    if (side ? holdB : holdW) {
      const auto starts = startsOf(side);
      unique_ptr<Holder> last;
      for (int r = 0; r < 6; r++) {
        auto h = make_unique<Holder>(side, s[side ? 2 : 1], r + 1);
        h->wNew = r ? 0 : 30;
        h->wPawn = 2;
        h->old = last.get();
        if (!h->write(starts, 8000000)) {
          printf("%s: %zu lines, stopped\n", side ? "Black" : "White", h->line.size());
          break;
        }
        printf("%s doesn't lose: %zu lines, %.1fs\n", side ? "Black" : "White", h->line.size(), secs());
        fflush(stdout);
        if (!last || h->line.size() < last->line.size()) save(h->tidy(starts), file + (side ? "-black.txt" : "-white.txt"));
        last = std::move(h);
      }
    }
  if (holdW && holdB) lean(start, file, "drawn", 0);
}
