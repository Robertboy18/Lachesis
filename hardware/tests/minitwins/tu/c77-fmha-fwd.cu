// c77-fmha-fwd mini twin: CUTLASS v4.8.1 (91843b7) examples/77_blackwell_fmha/77_blackwell_fmha.cu, FwdRunner<false,
// TileShape, ..., NoMask, Option<kIsPersistent, false_type>> (f16 Q/K/V, f32 accumulate and softmax, f16 O, the individual
// tile scheduler), with its head dimension 64 -> 32. The example runs head dimension 32 only in its FP8 build
// (77_blackwell_fmha.cu:1009-1020, under #ifdef FP8), so f16 at 32 has no upstream run; no assert on the head-dimension
// paths (64-byte swizzled Q/K/V, the K/V byte equality at mainloop :178, the correction's 16-column steps, the O epilogue)
// rejects it.
// The Q tile 256 (two softmax warpgroups of 128 rows) and the KV tile 128 are the only ones the example runs; the KV ring
// depth (StageCountKV = 3) and the Q ring (2) are constants of the mainloop. The forward headers are copied, unchanged, into
// ex77/ from the example's collective/ and kernel/ folders. build.sh compiles this twin for sm_100a, then applies the
// recorded target-b300 retarget to sm_103a so the sm_103a-only tcgen05.ld.red path is not selected.
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/device_kernel.h"
#include "collective/sm100_fmha_fwd_mainloop_tma_warpspecialized.hpp"
#include "collective/sm100_fmha_fwd_epilogue_tma_warpspecialized.hpp"
#include "kernel/sm100_fmha_fwd_kernel_tma_warpspecialized.hpp"

using namespace cute;

using Element = cutlass::half_t;
using ElementAccumulatorQK = float;
using ElementAccumulatorPV = float;
using ElementOut = cutlass::half_t;
using TileShape = Shape<_256, _128, _32>;
using ProblemShape = cute::tuple<int, int, int, cute::tuple<cute::tuple<int, int>, int>>;
using StrideQ = cute::tuple<int, _1, cute::tuple<cute::tuple<int, int>, int>>;
using StrideK = cute::tuple<int, _1, cute::tuple<cute::tuple<_0, int>, int>>;
using StrideV = StrideK;
using StrideO = StrideQ;
using StrideLSE = cute::tuple<_1, cute::tuple<cute::tuple<int, int>, int>>;

using Mainloop = cutlass::fmha::collective::Sm100FmhaFwdMainloopTmaWarpspecialized<
    Element, ElementAccumulatorQK, ElementAccumulatorPV, TileShape, StrideQ, StrideK, StrideV,
    cutlass::fmha::collective::NoMask>;
using Kernel = cutlass::fmha::kernel::Sm100FmhaFwdKernelTmaWarpspecialized<
    ProblemShape, Mainloop,
    cutlass::fmha::collective::Sm100FmhaFwdEpilogueTmaWarpspecialized<
        ElementOut, ElementAccumulatorPV, typename Mainloop::TileShapePV, StrideO, StrideLSE>,
    cutlass::fmha::kernel::IndividualTileScheduler>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::device_kernel<Kernel>); }
