/* gpu.hpp: PairY::solve on the graphics chip. The same rules, the same words; the pages of the big tables are used where they are. */
#pragma once
typedef unsigned long long u64;
struct GpuTab { int t; u64 path; const u64* p; }; struct GpuHit { int t; u64 O; const u64 *y, *n; };
struct GpuJob { int y; u64 V, O, wpa, opa; const u64 *SY, *SN; int nLess = 0, nOuts = 0, nTakeV = 0, nPush = 0, nHits = 0; GpuTab less[8], outs[16], takeV[8], push[16]; GpuHit hits[16]; u64 *B, *W; int rounds = 0; double secs = 0; int queen = -1; /* Black's second queen, she stays there */ const u64* plain = nullptr; /* Black to move, without her */ };
extern "C" bool gpuReady(const u64* KA, const u64* NA, const u64* QALL, const u64* RAY /* 8 * 64 */, const u64* BETW /* 64 * 64 */); extern "C" bool gpuSolve(GpuJob& j);
