/* state.hpp: everything the engine has worked out, to a file and back. The tables themselves have to be there already (build, exact) */
#pragma once
typedef long long i64;
template <class T> static void putv(FILE* f, const vector<T>& v) { const u64 n = v.size(); fwrite(&n, 8, 1, f); if (n) fwrite(v.data(), sizeof(T), n, f); }
template <class T> static bool getv(FILE* f, vector<T>& v) { u64 n; if (fread(&n, 8, 1, f) != 1 || n > 1ull << 32) return false; v.resize(n); v.shrink_to_fit(); return !n || fread(v.data(), sizeof(T), n, f) == n; }
static void puti(FILE* f, i64 v) { fwrite(&v, 8, 1, f); } static i64 geti(FILE* f) { i64 v = -1; if (fread(&v, 8, 1, f) != 1) return -1; return v; }
static bool saveState(Ex& e, const string& file) { FILE* f = fopen((file + ".tmp").c_str(), "wb"); if (!f) return false; setvbuf(f, nullptr, _IOFBF, 1 << 22); puti(f, e.round); puti(f, e.A.size()); puti(f, e.B.size()); for (auto& t : e.A) puti(f, t.made), puti(f, t.changed), putv(f, t.c);
  for (auto& t : e.B) { puti(f, t.made); puti(f, t.changed); puti(f, t.allowed); putv(f, t.cb); putv(f, t.cw); putv(f, t.b4); putv(f, t.w4); putv(f, t.ce); }
  puti(f, e.Fs.size()); for (auto& p : e.Fs) { puti(f, p.first.first); puti(f, p.first.second); auto& t = p.second; puti(f, t.made); puti(f, t.changed); putv(f, t.last); putv(f, t.cb); putv(f, t.cw); }
  puti(f, e.P.size()); for (auto& p : e.P) { puti(f, p.first.first); puti(f, p.first.second); auto& t = p.second; puti(f, t.mode); puti(f, t.changed); puti(f, t.made); for (int j = 0; j < 2; j++) putv(f, t.cb[j]), putv(f, t.cs[j]); }
  puti(f, 4711); const bool ok = !ferror(f); if (fclose(f) || !ok) { remove((file + ".tmp").c_str()); return false; } return !rename((file + ".tmp").c_str(), file.c_str()); }
static bool loadState(Ex& e, const string& file) { FILE* f = fopen(file.c_str(), "rb"); if (!f) return false; setvbuf(f, nullptr, _IOFBF, 1 << 22); const i64 r = geti(f); if (geti(f) != (i64)e.A.size() || geti(f) != (i64)e.B.size()) { fclose(f); return false; } bool ok = true; e.round = r; for (auto& t : e.A) { t.made = geti(f); t.changed = geti(f); ok = ok && getv(f, t.c); }
  for (auto& t : e.B) { t.made = geti(f); t.changed = geti(f); t.allowed = geti(f); ok = ok && getv(f, t.cb) && getv(f, t.cw) && getv(f, t.b4) && getv(f, t.w4) && getv(f, t.ce); }
  for (i64 n = geti(f); ok && n > 0; n--) { const u64 V = geti(f), O = geti(f); auto& t = e.Fs[{V, O}]; t.made = geti(f); t.changed = geti(f); ok = getv(f, t.last) && getv(f, t.cb) && getv(f, t.cw); }
  for (i64 n = geti(f); ok && n > 0; n--) { const u64 V = geti(f), O = geti(f); auto& t = e.P[{V, O}]; t.mode = geti(f); t.changed = geti(f); t.made = geti(f); for (int j = 0; j < 2; j++) ok = ok && getv(f, t.cb[j]) && getv(f, t.cs[j]); }
  ok = ok && geti(f) == 4711; fclose(f); return ok; }
