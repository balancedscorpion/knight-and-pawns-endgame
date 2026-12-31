#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstring>
#include "gpu.hpp"
static const char* SRC = R"MSL(
#include <metal_stdlib>
using namespace metal;
struct Tables { ulong KA[64], NA[64], QALL[64], RAY[8][64], BETW[64][64]; };
struct P { ulong S, V, O, wpa, opa, crowns, path, O1; int y, t; uint round, pad, at, more; };
static inline bool has(ulong a, uint s) { return (a >> s) & 1ul; }
static inline ulong bit(uint s) { return 1ul << s; }
static inline uint lo1(ulong x) { const uint a = uint(x); return a ? ctz(a) : 32u + ctz(uint(x >> 32)); }
static inline uint hi1(ulong x) { const uint b = uint(x >> 32); return b ? 63u - clz(b) : 31u - clz(uint(x)); }
static inline ulong qa(constant Tables& T, ulong occ, uint t) { ulong a = 0; for (int d = 0; d < 8; d++) { ulong r = T.RAY[d][t]; const ulong x = r & occ; if (x) { const uint f = d < 4 ? lo1(x) : hi1(x); r &= ~T.RAY[d][f]; } a |= r; } return a; }
static inline ulong up(ulong g, ulong p, uint s) { const ulong f = p; g |= p & (g << s); p &= p << s; g |= p & (g << (2 * s)); p &= p << (2 * s); g |= p & (g << (4 * s)); return (g << s) & f; }
static inline ulong down(ulong g, ulong p, uint s) { const ulong f = p; g |= p & (g >> s); p &= p >> s; g |= p & (g >> (2 * s)); p &= p >> (2 * s); g |= p & (g >> (4 * s)); return (g >> s) & f; }
/* from where a queen gets to a square of the set over free squares */
static inline ulong moveQ(ulong fr, ulong set) { const ulong A = 0xFEFEFEFEFEFEFEFEul, H = 0x7F7F7F7F7F7F7F7Ful; return up(set, fr, 8) | down(set, fr, 8) | up(set, fr & A, 1) | down(set, fr & H, 1) | up(set, fr & A, 9) | down(set, fr & A, 7) | up(set, fr & H, 7) | down(set, fr & H, 9); }
static inline ulong calm(constant Tables& T, int y, ulong S, uint K, uint Y, uint k) { if (y == 3) return has(T.NA[Y], k) ? 0ul : ~0ul; const ulong b = T.BETW[Y][k]; if (!has(T.QALL[Y], k) || (b & (S | bit(K)))) return ~0ul; return b; }
struct At { uint K, k, X, Y; ulong two; };
static inline At at(uint i) { At a; a.K = i >> 18; a.k = (i >> 12) & 63; a.X = (i >> 6) & 63; a.Y = i & 63; a.two = bit(a.K) | bit(a.k) | bit(a.X) | bit(a.Y); return a; }
static inline bool fine(constant Tables& T, At a, ulong S) { return a.K != a.k && a.X != a.K && a.X != a.k && a.Y != a.K && a.Y != a.k && a.Y != a.X && !(a.two & S) && !has(T.KA[a.K], a.k); }
static inline uint t3(uint K, uint k, uint X) { return K << 12 | k << 6 | X; }

kernel void startW(device ulong* W [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); if (!fine(T, a, p.S)) { W[i] = 0; return; } const ulong men = p.S | a.two; ulong l = ~men & ~p.wpa;
  if (has(p.wpa, a.k) || has(T.NA[a.X], a.k)) l = 0; else if (p.y == 3) { if (has(T.NA[a.Y], a.k)) l = 0; } else if (has(T.QALL[a.Y], a.k) && !(T.BETW[a.Y][a.k] & men)) l &= T.BETW[a.Y][a.k];
  for (ulong c = p.crowns & ~a.two; c; c &= c - 1) l &= c & (~c + 1); W[i] = l; }

kernel void outW(device ulong* W [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* D [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  const ulong l = W[i]; if (!l) return; const At a = at(i); if (!(p.path & a.two)) W[i] = l & (D[i] | p.path); }

kernel void lessW(device ulong* W [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* D [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  ulong l = W[i]; if (!l) return; const At a = at(i); const uint t = uint(p.t); const ulong men = p.S | a.two;
  if (has(T.KA[a.K] & ~T.KA[a.k], t)) l &= D[(i & 0x3FFFFu) | t << 18]; if (has(T.NA[a.X], t)) l &= D[(i & ~0xFC0u) | t << 6];
  if (p.y == 3) { if (has(T.NA[a.Y], t)) l &= D[(i & ~63u) | t]; } else if (has(T.QALL[a.Y], t) && !(T.BETW[a.Y][t] & men)) l &= D[(i & ~63u) | t] | T.BETW[a.Y][t]; W[i] = l; }

kernel void startB(device ulong* B [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device ulong* G [[buffer(3)]], device const ulong* SY [[buffer(4)]], device const ulong* SN [[buffer(5)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); if (!fine(T, a, p.S)) { B[i] = 0; G[i] = 0; return; } if (has(p.opa, a.K)) { B[i] = ~0ul; G[i] = ~0ul; return; } const ulong men = p.S | a.two; const uint K = a.K, k = a.k, X = a.X, Y = a.Y;
  ulong h = qa(T, men, K); const ulong kings = T.KA[k] & ~T.KA[K] & ~p.O & ~bit(K);
  if (has(kings, X)) h |= SY[t3(K, X, Y)] & calm(T, p.y, p.S, K, Y, X); if (has(kings, Y)) h |= SN[t3(K, Y, X)] & calm(T, 3, p.S, K, X, Y);
  if (has(SN[t3(K, k, X)] & calm(T, 3, p.S, K, X, k), Y)) h |= qa(T, men, Y); if (has(SY[t3(K, k, Y)] & calm(T, p.y, p.S, K, Y, k), X)) h |= qa(T, men, X);
  if (p.more & 1) { /* a second queen is always enough: too good to be true, only to see what it could bring */ for (ulong c = ((p.O & 0xFF00ul) >> 8) & ~men; c; c &= c - 1) h |= ~(c & (~c + 1)); if (p.opa & 0xFFul & (bit(X) | bit(Y))) h = ~0ul; }
  B[i] = ~men; G[i] = h & ~men; }

/* Black has a second queen on t. Where she attacks White's king all is well, unless the other one stands in between. N: Black has only one queen */
kernel void statB(device ulong* B [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device ulong* G [[buffer(3)]], device const ulong* N [[buffer(4)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); if (!fine(T, a, p.S) || has(p.opa, a.K)) return; const ulong men = p.S | a.two; const uint v = uint(p.t); const bool hit = has(qa(T, men, v), a.K); ulong g = 0; if (hit) g = ~T.BETW[v][a.K] & ~men;
  if (hit || has(N[i], v)) { const ulong z = bit(a.K) | bit(a.X) | bit(a.Y); g |= z; B[i] |= z; } if (g) G[i] |= g; }

/* White's pawn on t is taken: D is the table without it */
kernel void takeB(device ulong* G [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* D [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); if (!fine(T, a, p.S) || has(p.opa, a.K)) return; const ulong men = p.S | a.two; const uint t = uint(p.t); ulong h = 0;
  if (has(T.KA[a.k] & ~T.KA[a.K], t)) h |= D[(i & ~0x3F000u) | t << 12] & ~bit(t); if (has(D[i], t)) h |= qa(T, men, t); if (h) G[i] |= h & ~men; }

kernel void pushB(device ulong* G [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* D [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); if (!fine(T, a, p.S) || has(p.opa, a.K)) return; const ulong men = p.S | a.two; if (!(p.path & men)) G[i] |= D[i] & ~p.path & ~men; }

/* Black's pawn takes a man on t */
kernel void hitB(device ulong* G [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* DY [[buffer(3)]], device const ulong* DN [[buffer(4)]], uint i [[thread_position_in_grid]]) {
  const At a = at(i); const uint t = uint(p.t); if (a.X != t && a.Y != t) return; if (!fine(T, a, p.S) || has(p.opa, a.K)) return; const ulong men = p.S | a.two, S1 = p.V | p.O1; ulong h = 0;
  if (a.X == t && (p.pad & 1)) h |= DY[t3(a.K, a.k, a.Y)] & calm(T, p.y, S1, a.K, a.Y, a.k); if (a.Y == t && (p.pad & 2)) h |= DN[t3(a.K, a.k, a.X)] & calm(T, 3, S1, a.K, a.X, a.k); G[i] |= h & ~men; }

/* which rows (K, k, X) have to be looked at again: those where something has changed that they are built on. S: when a row changed last */
kernel void rowsW(device uchar* N [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ushort* S [[buffer(3)]], uint r [[thread_position_in_grid]]) {
  const uint K = r >> 12, X = r & 63; bool n = p.at == 1 || S[r] + 1u == p.at; for (ulong c = T.KA[K]; c && !n; c &= c - 1) n = S[(r & 0xFFFu) | lo1(c) << 12] + 1u == p.at; for (ulong c = T.NA[X]; c && !n; c &= c - 1) n = S[(r & ~63u) | lo1(c)] + 1u == p.at; N[r] = n; }
kernel void rowsB(device uchar* N [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ushort* S [[buffer(3)]], uint r [[thread_position_in_grid]]) {
  const uint k = (r >> 6) & 63; bool n = p.at == 1 || S[r] == p.at; for (ulong c = T.KA[k]; c && !n; c &= c - 1) n = S[(r & ~0xFC0u) | lo1(c) << 6] == p.at; N[r] = n; }

kernel void stepW(device ulong* W [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* B [[buffer(3)]], device atomic_uint* flag [[buffer(4)]], device const uchar* N [[buffer(5)]], device ushort* S [[buffer(6)]], uint i [[thread_position_in_grid]]) {
  if (!N[i >> 6]) return; const ulong l = W[i]; if (!l) return; ulong n = l; const ulong lost = p.more & 2 ? 0ul : ~0ul; /* with a second queen the square of the first one says what holds without her */ const At a = at(i); const ulong stop = p.S | bit(a.K) | bit(a.k) | bit(a.X), men = p.S | a.two;
  for (ulong c = T.KA[a.K] & ~T.KA[a.k] & ~men; c && n; c &= c - 1) { const uint t = lo1(c); n &= B[(i & 0x3FFFFu) | t << 18] & ~(bit(t) & lost); }
  for (ulong c = T.NA[a.X] & ~men; c && n; c &= c - 1) { const uint t = lo1(c); n &= B[(i & ~0xFC0u) | t << 6] & ~(bit(t) & lost); }
  if (p.y == 3) { for (ulong c = T.NA[a.Y] & ~men; c && n; c &= c - 1) { const uint t = lo1(c); n &= B[(i & ~63u) | t] & ~(bit(t) & lost); } }
  else for (ulong c = qa(T, stop, a.Y) & ~stop; c && n; c &= c - 1) { const uint t = lo1(c); n &= (B[(i & ~63u) | t] & ~(bit(t) & lost)) | T.BETW[a.Y][t]; }
  if (n != l) { W[i] = n; S[i >> 6] = ushort(p.at); atomic_store_explicit(&flag[p.round], 1u, memory_order_relaxed); } }

kernel void stepB(device ulong* B [[buffer(0)]], constant P& p [[buffer(1)]], constant Tables& T [[buffer(2)]], device const ulong* W [[buffer(3)]], device atomic_uint* flag [[buffer(4)]], device const ulong* G [[buffer(5)]], device const uchar* N [[buffer(6)]], device ushort* S [[buffer(7)]], uint i [[thread_position_in_grid]]) {
  if (!N[i >> 6]) return; const ulong now = B[i]; ulong rest = now & ~G[i]; if (!rest) return; const At a = at(i); const ulong men = p.S | a.two;
  for (ulong c = T.KA[a.k] & ~T.KA[a.K] & ~men; c && rest; c &= c - 1) { const uint t = lo1(c); rest &= ~W[(i & ~0x3F000u) | t << 12] | bit(t); }
  if (!rest) return; const ulong wh = W[i] & ~men; if (wh) rest &= ~moveQ(~men, wh); if (rest) { B[i] = now & ~rest; S[i >> 6] = ushort(p.at); atomic_store_explicit(&flag[p.round], 1u, memory_order_relaxed); } }
)MSL";
struct Tables { u64 KA[64], NA[64], QALL[64], RAY[8][64], BETW[64][64]; };
struct P { u64 S, V, O, wpa, opa, crowns, path, O1; int y, t; unsigned round, pad, at, more; };
static id<MTLDevice> dev; static id<MTLCommandQueue> queue; static id<MTLBuffer> tables, good, flags, needW, needB, whenW, whenB; static NSMutableDictionary<NSString*, id<MTLComputePipelineState>>* pipes; static const size_t BIG = (1ull << 24) * 8, SMALL = (1ull << 18) * 8;
extern "C" bool gpuReady(const u64* KA, const u64* NA, const u64* QALL, const u64* RAY, const u64* BETW) { @autoreleasepool {
  if (dev) return true; dev = MTLCreateSystemDefaultDevice(); if (!dev) { fprintf(stderr, "no graphics chip\n"); return false; } NSError* e = nil; id<MTLLibrary> lib = [dev newLibraryWithSource:[NSString stringWithUTF8String:SRC] options:[MTLCompileOptions new] error:&e]; if (!lib) { fprintf(stderr, "%s\n", e.localizedDescription.UTF8String); dev = nil; return false; }
  queue = [dev newCommandQueue]; pipes = [NSMutableDictionary new]; for (NSString* n in lib.functionNames) { id<MTLComputePipelineState> s = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:n] error:&e]; if (!s) { fprintf(stderr, "%s: %s\n", n.UTF8String, e.localizedDescription.UTF8String); dev = nil; return false; } pipes[n] = s; }
  Tables T; memcpy(T.KA, KA, 512); memcpy(T.NA, NA, 512); memcpy(T.QALL, QALL, 512); memcpy(T.RAY, RAY, 4096); memcpy(T.BETW, BETW, 32768); tables = [dev newBufferWithBytes:&T length:sizeof T options:MTLResourceStorageModeShared]; good = [dev newBufferWithLength:BIG options:MTLResourceStorageModePrivate]; flags = [dev newBufferWithLength:4096 options:MTLResourceStorageModeShared]; needW = [dev newBufferWithLength:1 << 18 options:MTLResourceStorageModePrivate]; needB = [dev newBufferWithLength:1 << 18 options:MTLResourceStorageModePrivate]; whenW = [dev newBufferWithLength:1 << 19 options:MTLResourceStorageModeShared]; whenB = [dev newBufferWithLength:1 << 19 options:MTLResourceStorageModeShared]; return tables && good && flags && needW && needB && whenW && whenB; } }
static id<MTLBuffer> wrap(const u64* p) { id<MTLBuffer> b = [dev newBufferWithBytesNoCopy:(void*)p length:BIG options:MTLResourceStorageModeShared deallocator:nil]; if (!b) { fprintf(stderr, "a table can't be shown to the graphics chip\n"); exit(1); } return b; }
extern "C" bool gpuSolve(GpuJob& j) { @autoreleasepool {
  P p; memset(&p, 0, sizeof p); p.S = j.V | j.O; p.V = j.V; p.O = j.O; p.wpa = j.wpa; p.opa = j.opa; p.crowns = (j.V & 0x00FF000000000000ull) << 8; p.y = j.y; p.more = (getenv("CROWN2") ? atoi(getenv("CROWN2")) & 1 : 0) | (j.queen >= 0 ? 2 : 0); if (j.queen >= 0 && !j.plain) { fprintf(stderr, "no table without the second queen\n"); return false; }
  id<MTLBuffer> B = wrap(j.B), W = wrap(j.W), SY = [dev newBufferWithBytes:j.SY length:SMALL options:MTLResourceStorageModeShared], SN = [dev newBufferWithBytes:j.SN length:SMALL options:MTLResourceStorageModeShared];
  id<MTLComputeCommandEncoder> enc = nil; auto go = [&](NSString* name, NSArray<id<MTLBuffer>>* bufs, const P& q, size_t size = 1 << 24) { id<MTLComputePipelineState> s = pipes[name]; [enc setComputePipelineState:s]; [enc setBuffer:bufs[0] offset:0 atIndex:0]; [enc setBytes:&q length:sizeof q atIndex:1]; [enc setBuffer:tables offset:0 atIndex:2]; for (NSUInteger i = 1; i < bufs.count; i++) [enc setBuffer:bufs[i] offset:0 atIndex:i + 2]; [enc dispatchThreads:MTLSizeMake(size, 1, 1) threadsPerThreadgroup:MTLSizeMake(512, 1, 1)]; };
  auto done = [&](id<MTLCommandBuffer> c) { [enc endEncoding]; [c commit]; [c waitUntilCompleted]; if (c.status != MTLCommandBufferStatusCompleted) { fprintf(stderr, "the graphics chip failed: %s\n", c.error.localizedDescription.UTF8String); return false; } j.secs += c.GPUEndTime - c.GPUStartTime; return true; };
  { id<MTLCommandBuffer> c = [queue commandBuffer]; enc = [c computeCommandEncoder]; go(@"startW", @[W], p); for (int i = 0; i < j.nOuts; i++) { P q = p; q.path = j.outs[i].path; go(@"outW", @[W, wrap(j.outs[i].p)], q); } for (int i = 0; i < j.nLess; i++) { P q = p; q.t = j.less[i].t; go(@"lessW", @[W, wrap(j.less[i].p)], q); }
    go(@"startB", @[B, good, SY, SN], p); if (j.queen >= 0) { P q = p; q.t = j.queen; go(@"statB", @[B, good, wrap(j.plain)], q); } for (int i = 0; i < j.nTakeV; i++) { P q = p; q.t = j.takeV[i].t; go(@"takeB", @[good, wrap(j.takeV[i].p)], q); } for (int i = 0; i < j.nPush; i++) { P q = p; q.path = j.push[i].path; go(@"pushB", @[good, wrap(j.push[i].p)], q); }
    for (int i = 0; i < j.nHits; i++) { P q = p; q.t = j.hits[i].t; q.O1 = j.hits[i].O; q.pad = (j.hits[i].y ? 1 : 0) | (j.hits[i].n ? 2 : 0); id<MTLBuffer> y = j.hits[i].y ? [dev newBufferWithBytes:j.hits[i].y length:SMALL options:MTLResourceStorageModeShared] : SY, n = j.hits[i].n ? [dev newBufferWithBytes:j.hits[i].n length:SMALL options:MTLResourceStorageModeShared] : SN; go(@"hitB", @[good, y, n], q); } if (!done(c)) return false; }
  unsigned* f = (unsigned*)flags.contents; memset(whenW.contents, 0, 1 << 19); memset(whenB.contents, 0, 1 << 19); for (j.rounds = 0;;) { memset(f, 0, 4096); const int n = 8; id<MTLCommandBuffer> c = [queue commandBuffer]; enc = [c computeCommandEncoder]; for (int r = 0; r < n; r++) { P q = p; q.round = r; q.at = j.rounds + r + 1; go(@"rowsW", @[needW, whenB], q, 1 << 18); go(@"stepW", @[W, B, flags, needW, whenW], q); go(@"rowsB", @[needB, whenW], q, 1 << 18); go(@"stepB", @[B, W, flags, good, needB, whenB], q); } if (!done(c)) return false; for (int r = 0; r < n; r++) { j.rounds++; if (!f[r]) return true; } if (j.rounds > 60000) { fprintf(stderr, "too many rounds\n"); return false; } } } }
