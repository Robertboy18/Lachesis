// cutlass-sm100-streamk mini twin: the corpus TU (<work>/corpus/cutlass-sm100-streamk/tu.cu, the configuration of
// CUTLASS v4.8.1 test/unit/gemm/device/sm100_tensorop_gemm/extra_tests/sm100_gemm_f16_f16_f16_tensor_op_f32_stream_k.cu:59-95
// with cluster 1x1x1), its types unchanged except:
//   MmaTileShape 128x128x64 -> 128x16x64: N only; M stays 128 (1SM, the TMEM lane layout the epilogue reads), N=16 as in
//     CUTLASS's own narrow-N tests and c92's production tile.
//   Epilogue tile Auto -> 128x8: with N=16 Auto gives one 128x16 subtile per tile, and the builder sets the TMA-store
//     ring's depth to min(subtiles, 2) (cutlass/epilogue/collective/builders/sm100_builder.inl:1113-1115), so the store
//     ring would stop wrapping; two 128x8 subtiles per tile keep it at depth 2.
//   Ring depths A/B 6 -> 2, CLC response 2 -> 2, accumulator 4 -> 2 (restage.hpp).
// Stream-K (PersistentTileSchedulerSm100StreamK, its workspace locks and fixup) is unchanged: it is chosen at run time by
// the problem and the SM count the launch gives.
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

using ElementA = cutlass::half_t;
using LayoutA = cutlass::layout::RowMajor;
using ElementB = cutlass::half_t;
using LayoutB = cutlass::layout::RowMajor;
using ElementAccumulator = float;
using LayoutC = cutlass::layout::ColumnMajor;
using MmaTileShape_MNK = Shape<_128,_16,_64>;
using ClusterShape_MNK = Shape<_1,_1,_1>;

using CollectiveEpilogue = typename cutlass::epilogue::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    MmaTileShape_MNK, ClusterShape_MNK,
    Shape<_128,_8>,
    float, float,
    cutlass::half_t, LayoutC, 8,
    cutlass::half_t, LayoutC, 8,
    cutlass::epilogue::TmaWarpSpecialized1Sm
  >::CollectiveOp;

using BuiltMainloop = typename cutlass::gemm::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    ElementA, LayoutA, 8,
    ElementB, LayoutB, 8,
    ElementAccumulator,
    MmaTileShape_MNK, ClusterShape_MNK,
    cutlass::gemm::collective::StageCountAutoCarveout<static_cast<int>(sizeof(typename CollectiveEpilogue::SharedStorage))>,
    cutlass::gemm::KernelTmaWarpSpecialized1SmSm100
  >::CollectiveOp;
using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;

using GemmKernel = cutlass::gemm::kernel::GemmUniversal<
    Shape<int,int,int,int>, CollectiveMainloop, CollectiveEpilogue, cutlass::gemm::StreamKScheduler>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::device_kernel<GemmKernel>); }
