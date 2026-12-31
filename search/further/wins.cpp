/* host <white> <black> <threads> <socket>: does the complete search once and keeps it. Then every line on the socket is "<library> <arguments>": the library's run(F, arguments) is called. */
#include "tree.hpp"
#include "queens2.hpp"
#include <dlfcn.h>
#include <csignal>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
int main(int argc, char** argv) { signal(SIGPIPE, SIG_IGN); init3(); for (const char* e : {"HOPEW", "SECOND"}) if (getenv(e) && atoi(getenv(e)) & 4) { setHook(atoi(argv[3])); break; } if (getenv("KNIGHTS")) { kn::build(atoi(argv[3])); SURE = [](const Fight& p) { if (p.xt != 3 || p.B) return false; const int n = kn::need(p.K, p.k, p.N, p.Q, p.W, p.B, p.x); return n >= 0 && n <= 23; }; } static Third F, G; const Key root{files(argv[1], 1), files(argv[2], 6), 0, false}; F.P.waitFrom = 9; F.P.high = 7; F.P.queenMax = 3; F.keep = true; F.runAll({root}, atoi(argv[3]));
  { const Table* t = F.find(root); auto h = [&](int K, int k, int n) { return has(t->w[at(K, k)], n) ? '1' : '0'; }; struct rusage ru; getrusage(RUSAGE_SELF, &ru); fprintf(stderr, "%s %s: %c%c%c%c  %.1f GB, %.0f CPU-s\nready\n", argv[1], argv[2], h(4, 60, 6), h(4, 60, 1), h(3, 59, 1), h(3, 59, 6), ru.ru_maxrss / 1e9, double(clock()) / CLOCKS_PER_SEC); }
  Third* both[2] = {&F, &G}; int many = 1; if (getenv("SECOND")) { G.P = Policy(); G.P.waitFrom = 9; G.P.high = 7; G.P.queenMax = 3; G.keep = true; G.opt = F.opt; G.opt.HOPEW = atoi(getenv("SECOND")); if (getenv("SECONDU")) G.opt.UNDER = atoi(getenv("SECONDU")); G.runAll({root}, atoi(argv[3])); many = 2; const Table* t = G.find(root); auto h = [&](int K, int k, int n) { return has(t->w[at(K, k)], n) ? '1' : '0'; }; fprintf(stderr, "second: %c%c%c%c\nready 2\n", h(4, 60, 6), h(4, 60, 1), h(3, 59, 1), h(3, 59, 6)); }
  unlink(argv[4]); const int s = socket(AF_UNIX, SOCK_STREAM, 0); sockaddr_un a{}; a.sun_family = AF_UNIX; strncpy(a.sun_path, argv[4], sizeof a.sun_path - 1); if (::bind(s, (sockaddr*)&a, sizeof a) || ::listen(s, 8)) { perror("socket"); return 1; } int n = 0;
  for (;;) { const int c = ::accept(s, nullptr, nullptr); if (c < 0) continue; string l; char ch; while (read(c, &ch, 1) == 1 && ch != '\n') l += ch; if (l == "quit") { unlink(argv[4]); return 0; }
    const string lib = l.substr(0, l.find(' ')), args = l.find(' ') == string::npos ? "" : l.substr(l.find(' ') + 1), copy = string(getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp") + "/endgame-" + to_string(getpid()) + "-" + to_string(n++) + ".dylib"; string say = "done\n";
    { ifstream in(lib, ios::binary); ofstream out(copy, ios::binary); out << in.rdbuf(); } void* h = dlopen(copy.c_str(), RTLD_NOW | RTLD_LOCAL); if (!h) say = string("no library: ") + dlerror() + "\n"; else { auto run = (string(*)(Third**, int, const Key&, const string&))dlsym(h, "run"); if (!run) say = "no run\n"; else say = run(both, many, root, args) + "\n"; } unlink(copy.c_str());
    if (write(c, say.data(), say.size()) < 0) perror("write"); close(c); } }
