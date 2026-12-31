/* ex15: as ex14, with save <file> and load <file>. ex14: as ex13, and libraries in a copy of the program. ex13: as ex12, and exact sets from a file (sets). ex12: with the better waiting rule. ex11: as ex10, but exact sets are kept on disk.
   ex10 <threads> <white> <black>: keeps all tables in memory and takes commands. The sets for two white men:
   exact <white pawns> <all pawns> [waiting]   from now on these are worked out exactly (up to so many pawns), with the waiting rule (up to so many pawns, or one more); the others are off
   slices                                the slices of pairsx/ (no white pawn, at most one black one), the others are off, waiting is hope
   n <white pawns> <black pawns> <0|1>   all sets with so many pawns on (hope) or off ('*': any)
   f <files of V|*> <files of O|*> <0|1> by files, as "ce" or "-"
   delay <mask> | run | lib <library> <arguments> | q */
#include "exact3.hpp"
#include "state.hpp"
#include <csignal>
#include <dlfcn.h>
#include <iostream>
#include <sstream>
#include <sys/wait.h>
#include <unistd.h>
static string filesOf(u64 O) { string s; for (int c = 0; c < 8; c++) for (int r = 0; r < 8; r++) if (has(O, r * 8 + c)) s += 'a' + c; return s.empty() ? "-" : s; }
int main(int argc, char** argv) { setvbuf(stdout, nullptr, _IOLBF, 0); init(); initQ(); initBetween(); initQT(); static Ex e(atoi(argv[1])); const auto [W, O] = rowOf(argv[2], argv[3]); e.build({{W, O}}); static unique_ptr<Exact2> x; signal(SIGPIPE, SIG_IGN); auto now = [] { return chrono::steady_clock::now(); }; auto since = [&](auto t0) { return chrono::duration<double>(now() - t0).count(); };
  auto put = [&](auto fits, int m) { int n = 0; for (auto& p : e.P) { if (p.second.mode >= 3 || !fits(p.first.first, p.first.second) || p.second.mode == m) continue; p.second.mode = m; p.second.changed = e.round + 1; n++; } printf("%d sets changed\n", n); };
  string l; while (getline(cin, l)) { istringstream i(l); string c; i >> c; if (c == "n") { string v, o; int m; i >> v >> o >> m; put([&](u64 V, u64 O) { return (v == "*" || atoi(v.c_str()) == cnt(V)) && (o == "*" || atoi(o.c_str()) == cnt(O)); }, m); }
    else if (c == "f") { string v, o; int m; i >> v >> o >> m; put([&](u64 V, u64 O) { return (v == "*" || filesOf(V) == v) && (o == "*" || filesOf(O) == o); }, m); }
    else if (c == "slices") loadSlices(e, 1, 0);
    else if (c == "exact") { /* exact <waiting up to so many pawns> <sets>: by the number of white and black pawns, for example 00 01 10 */ int w; i >> w; std::set<string> t; string q; int most = 0; while (i >> q) t.insert(q), most = max(most, q[0] + q[1] - 96); x.reset(new Exact2(e, [=](int, u64 V, u64 O) { return t.count(to_string(cnt(V)) + to_string(cnt(O))) > 0; }, most, w)); }
    else if (c == "sets") { /* sets <waiting up to so many pawns> <file>: exactly the sets in the lines D of the file, all others off */ int w; string f; i >> w >> f; static std::set<tuple<int, u64, u64>> t; t.clear(); int most = 0; { FILE* h = fopen(f.c_str(), "r"); char b[300]; while (h && fgets(b, 300, h)) { int y, z; unsigned long long V, O; if (b[0] == 'D' && sscanf(b, "D %d %d %llu %llu", &y, &z, &V, &O) == 4) { t.insert({y == 1 ? 3 : 0, V, O}); most = max(most, cnt(V) + cnt(O)); } } if (h) fclose(h); } printf("%zu sets, up to %d pawns\n", t.size(), most); x.reset(new Exact2(e, [=](int y, u64 V, u64 O) { return t.count({y, V, O}) > 0; }, most, w)); }
    else if (c == "delay") { i >> e.DELAY; int n = 0; for (auto& t : e.A) if (t.k.x == 3 && (t.k.O & 0xFF00) && !waysOf(t.k).news.empty()) t.made = 0, n++; printf("DELAY=%d, %d tables\n", e.DELAY, n); }
    else if (c == "run") { auto t0 = now(); e.run(); printf("Black holds %s, DELAY=%d (%.0f s)\n", e.flags(W, O).c_str(), e.DELAY, since(t0)); }
    else if (c == "lib" || c == "flib" || c == "blib") { /* flib: in a copy of this program; blib: the same, and go on at once */ vector<string> a; string w; while (i >> w) a.push_back(w); a.push_back(to_string((unsigned long long)x.get())); void* h = dlopen(a[0].c_str(), RTLD_NOW | RTLD_LOCAL); if (!h) { printf("%s\n", dlerror()); continue; } auto f = (void (*)(Ex&, u64, u64, const vector<string>&))dlsym(h, "go"); if (!f) printf("no go\n"); else if (c != "lib") { fflush(stdout); const pid_t p = fork(); if (p == 0) { new (&e.pool) Pool(atoi(argv[1])); auto t0 = now(); f(e, W, O, a); printf("done, copy %d (%.0f s)\n", (int)getpid(), since(t0)); fflush(stdout); _exit(0); } printf("copy %d\n", (int)p); fflush(stdout); if (c == "flib") { int st = 0; waitpid(p, &st, 0); printf("copy %d has ended (%d)\n", (int)p, st); } } else { auto t0 = now(); f(e, W, O, a); printf("done (%.0f s)\n", since(t0)); } }
    else if (c == "save") { string f; i >> f; auto t0 = now(); const bool ok = saveState(e, f); printf("%s %s (%.0f s)\n", ok ? "saved" : "NOT saved", f.c_str(), since(t0)); }
    else if (c == "load") { /* after exact, sets, n and f: with the same sets as when it was saved */ string f; i >> f; auto t0 = now(); if (!loadState(e, f)) { printf("can't load %s\n", f.c_str()); return 1; } if (x) for (int n = 0; n <= x->most; n++) x->level(n); printf("loaded %s (%.0f s)\n", f.c_str(), since(t0)); }
    else if (c == "q") return 0; else if (c != "") printf("? %s\n", l.c_str()); fflush(stdout); } }
