/* white <white> <black> <file>: the list for "White doesn't lose", with the colors swapped: his pawns stand still (they only take), and a new man of Black's is taken at once */
#include "plan.hpp"
int main(int argc, char** argv) {
  if (argc < 4) { printf("white <white> <black> <file>, for example: white ce adh w-ce-adh.txt\n"); return 1; }
  u64 V = 0, O = 0; for (const char* c = argv[2]; *c; c++) V |= bit(8 + *c - 'a'); for (const char* c = argv[1]; *c; c++) O |= bit(48 + *c - 'a');
  Tables S; vector<Key> todo; auto see = [&](const Key& k) { if (bare(k) || S.at.count(k)) return; S.add(k, ~(k.V | k.O)); todo.push_back(k); };
  see({0, 0, 1, V, O}); S.start = 0, S.side = 0;
  while (!todo.empty()) { const Key k = todo.back(); todo.pop_back(); if (k.x) continue;
    deps(k, [&](const Key& m) { if (m.y || (m.x && m.z)) return; /* his pawns don't step */ for (u64 a = m.O & ~k.O; a;) { const int t = pop(a); if (!has(k.V, t)) return; } see(m); }); }
  S.link(); const int n = S.T.size();
  /* each table as late as possible */
  vector<int> up(n, -1); function<int(int)> depth = [&](int i) { if (up[i] >= 0) return up[i]; int d = 0; for (auto& u : S.D[i]) d = max(d, depth(u.to) + 1); return up[i] = d; };
  const int top = depth(0); vector<int> o(n), l(n, top); for (int i = 0; i < n; i++) depth(i), o[i] = i; sort(o.begin(), o.end(), [&](int a, int b) { return up[a] > up[b]; });
  List L(S); for (int i : o) { L.I.push_back({i, l[i]}); for (auto& u : S.D[i]) l[u.to] = min(l[u.to], l[i] - 1); }
  L.lives(); L.save(argv[3], string(argv[1]) + " " + argv[2] + ", White doesn't lose"); }
