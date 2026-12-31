/* shorten <out> <all | FEN> <side: 0 or 8> <rounds> <limit> <list> [more lists]   (the best list last) */
#include "shorten.hpp"
#include "starts.hpp"
int main(int argc, char** argv) {
  auto t0 = chrono::steady_clock::now();
  auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  prepare();
  SIDE = atoi(argv[3]);
  const int rounds = atoi(argv[4]);
  const float limit = atoi(argv[5]);
  vector<Position> st;
  if (string(argv[2]) == "all")
    st = allStarts();
  else {
    const Position p = fromFen(argv[2]);
    if (p.turn == SIDE)
      st.push_back(p);
    else
      moves(p, st);
  }
  Graph g;
  for (int a = 6; a < argc; a++) {
    g.read(st, slurp(argv[a]), a + 1 == argc);
    printf("%6.1fs %s: %zu positions in all\n", secs(), argv[a], g.code.size());
    fflush(stdout);
  }
  g.link();
  printf("%6.1fs linked, %.1f numbers per position\n", secs(), (double)g.data.size() / g.code.size());
  fflush(stdout);
  size_t best = ~0ull;
  for (int r = 0; r < rounds; r++) {
    const size_t n = g.round(r % 3 ? .03 : 0, r % 4 == 3 ? .7 : 1, r % 2 ? .5 : .8, limit);
    printf("%6.1fs round %d: %zu%s\n", secs(), r + 1, n, n < best ? " *" : "");
    fflush(stdout);
    if (n < best) {
      best = n;
      g.best = g.pick;
    }
  }
  g.write(argv[1]);
  printf("%6.1fs written\n", secs());
}
