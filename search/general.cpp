/* The list for the general theorem:  general <file> <rounds> [threads]
   Each round writes a list, and the next one learns from it which positions are worth coming back to. The shortest list stays in <file>.
   Five rounds take about 40 minutes and 3 GB of memory. `shorten` then takes away another 5 %. */
#include "starts.hpp"
int main(int argc, char** argv) {
  auto t0 = chrono::steady_clock::now();
  auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  prepare();
  if (argc < 3) return 1;
  const int rounds = atoi(argv[2]);
  if (argc > 3) THREADS = atoi(argv[3]);
  const u64 W = bit(11) | bit(12);
  const vector<u64> sets = pawnSets();
  vector<Table> from;
  const u64 fileC = 0x0101010101010101ull << 2;
  auto like = [=](u64 B) { return cnt(B) == 3 && cnt(B & fileC) == 2 && cnt(B & fileC << 1) == 1; };
  /* White's pawns wait until Black's last pawn is gone. Only against two pawns on the c-file and one on the d-file (or the mirror image) d2 or e2 may step. */
  mayStep = [=](u64 V, u64 B) { return !B || ((V == W || mirror(V) == W) && (like(B) || like(mirror(B)))); };
  posts = bit(35) | bit(36); /* d5 and e5 */
  for (u64 P : sets) from.push_back({W, P, true, 0, {}, {}, {}, {}});
  solveAll(from);
  printf("%zu pawn sets, %zu tables, %.1fs\n", sets.size(), tables.size(), secs());
  fflush(stdout);
  const vector<Position> starts = allStarts();
  vector<u8> need;
  for (auto& p : starts) need.push_back(sayW(p, menOf(p)).need);
  int most = 0;
  for (u8 v : need) most = max(most, (int)v);
  printf("%zu starts (one of each pair of mirror images), hardest %d moves, %.1fs\n", starts.size(), most, secs());
  fflush(stdout);
  if (most >= BAD) return 1;
  vector<u32> by(starts.size());
  for (size_t i = 0; i < by.size(); i++) by[i] = i;
  stable_sort(by.begin(), by.end(), [&](u32 a, u32 b) { return need[a] > need[b]; });
  size_t best = ~0ull;
  for (int r = 0; r < rounds; r++) {
    allCosts();
    printf("%6.1fs costs\n", secs());
    fflush(stdout);
    Writer w(r + 1, r ? .02 : 0, 30000000);
    for (u32 i : by)
      if (w.settle(starts[i], 49) < 0) return 1;
    const Book b = tidy(w, starts);
    say(b, ("round " + to_string(r + 1)).c_str(), secs());
    if (b.line.size() < best) {
      best = b.line.size();
      save(b, argv[1]);
    }
    if (r + 1 < rounds) learnPrices(b, starts.size(), 1);
  }
}
