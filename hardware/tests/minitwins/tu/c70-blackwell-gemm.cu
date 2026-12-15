// c70-blackwell-gemm mini twin: CUTLASS v4.8.1 (91843b7) examples/70_blackwell_gemm/70_blackwell_fp16_gemm.cu, its types
// unchanged (f16 A row-major x f16 B column-major -> f32 C/D column-major, f32 accumulate, LinearCombination, GemmUniversal
// with the default CLC persistent scheduler, cluster 1x1x1) except:
//   MmaTileShape 128x128x64 -> 128x16x64: N is the only knob shrunk; M stays 128, so the MMA stays 1SM and the one-CTA
//     tile remains legal. N=16 is the smallest 1SM N used by the CUTLASS narrow-N tests and the other 1SM twins.
//   Schedules written out as the ones Auto picks for the full one-CTA kernel (1SM mainloop, 1SM epilogue).
//   Epilogue tile Auto -> 128x8: with N=16 Auto gives one 128x16 subtile per tile, and the builder sets the TMA-store
//     ring's depth to min(subtiles, 2) (cutlass/epilogue/collective/builders/sm100_builder.inl:1113-1115), so the store
//     ring would stop wrapping; two 128x8 subtiles per tile keep it at depth 2.
//   Ring depths A/B 6 -> 2, CLC response 2 -> 2, accumulator 4 -> 2 (restage.hpp).
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/numeric_types.h"
#include "cutlass/device_kernel.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#include "cutlass/gemm/kernel/tile_scheduler.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "restage.hpp"

using namespace cute;

using ElementA = cutlass::half_t;  using LayoutA = cutlass::layout::RowMajor;    constexpr int AlignmentA = 8;
using ElementB = cutlass::half_t;  using LayoutB = cutlass::layout::ColumnMajor; constexpr int AlignmentB = 8;
using ElementC = float;            using LayoutC = cutlass::layout::ColumnMajor; constexpr int AlignmentC = 4;
using ElementAccumulator = float;
using MmaTileShape_MNK = Shape<_128,_16,_64>;
using ClusterShape_MNK = Shape<_1,_1,_1>;

using CollectiveEpilogue = typename cutlass::epilogue::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    MmaTileShape_MNK, ClusterShape_MNK,
    Shape<_128,_8>,
    ElementAccumulator, ElementAccumulator,
    ElementC, LayoutC, AlignmentC,
    ElementC, LayoutC, AlignmentC,
    cutlass::epilogue::TmaWarpSpecialized1Sm
  >::CollectiveOp;

using BuiltMainloop = typename cutlass::gemm::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    ElementA, LayoutA, AlignmentA,
    ElementB, LayoutB, AlignmentB,
    ElementAccumulator,
    MmaTileShape_MNK, ClusterShape_MNK,
    cutlass::gemm::collective::StageCountAutoCarveout<static_cast<int>(sizeof(typename CollectiveEpilogue::SharedStorage))>,
    cutlass::gemm::KernelTmaWarpSpecialized1SmSm100
  >::CollectiveOp;
using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;

using GemmKernel = cutlass::gemm::kernel::GemmUniversal<Shape<int,int,int,int>, CollectiveMainloop, CollectiveEpilogue, void>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::device_kernel<GemmKernel>); }
