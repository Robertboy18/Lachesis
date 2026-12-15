// c92-moe-grouped-gemm mini twin: CUTLASS v4.8.1 (91843b7) examples/92_blackwell_moe_gemm/92_blackwell_moe_gemm_grouped.cu,
// ExampleRunner<KernelMixedTmaCpAsyncWarpSpecialized1SmSm100> (cluster 1x1x1, epilogue schedule Auto): e4m3 A row-major
// (TMA) x e4m3 B column-major (cp.async) -> f16 C/D column-major, f32 accumulate, LinearCombination, MoEProblemShape.
// Its tile 128x16x128 is already the narrowest; the only change is the ring depths, A/B 12 -> 2, CLC response 3 -> 2,
// accumulator 2 -> 2 (restage.hpp).
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/numeric_types.h"
#include "cutlass/device_kernel.h"
#include "cutlass/gemm/group_array_problem_shape.hpp"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "restage.hpp"

using namespace cute;

using LayoutA = cutlass::layout::RowMajor;
using LayoutB = cutlass::layout::ColumnMajor;
using LayoutC = cutlass::layout::ColumnMajor;
using LayoutD = cutlass::layout::ColumnMajor;
using ElementA = cutlass::float_e4m3_t;
using ElementB = cutlass::float_e4m3_t;
using ElementC = cutlass::half_t;
using ElementD = cutlass::half_t;
using ElementAccumulator = float;
using ElementCompute = float;
using MmaTileMNK = Shape<_128,_16,Int<128 / sizeof(ElementA)>>;
using ClusterShapeMNK = Shape<_1,_1,_1>;
static constexpr int AlignmentA = 128 / cutlass::sizeof_bits<ElementA>::value;
static constexpr int AlignmentB = 128 / cutlass::sizeof_bits<ElementB>::value;
static constexpr int AlignmentC = 128 / cutlass::sizeof_bits<ElementC>::value;
static constexpr int AlignmentD = 128 / cutlass::sizeof_bits<ElementD>::value;

using CollectiveEpilogue = typename cutlass::epilogue::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    MmaTileMNK, ClusterShapeMNK,
    cutlass::epilogue::collective::EpilogueTileAuto,
    ElementAccumulator, ElementCompute,
    ElementC, LayoutC, AlignmentC,
    ElementD, LayoutD, AlignmentD,
    cutlass::epilogue::collective::EpilogueScheduleAuto,
    cutlass::epilogue::fusion::LinearCombination<ElementC, ElementAccumulator>
  >::CollectiveOp;

using BuiltMainloop = typename cutlass::gemm::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    ElementA, LayoutA, AlignmentA,
    ElementB, LayoutB, AlignmentB,
    ElementAccumulator,
    MmaTileMNK, ClusterShapeMNK,
    cutlass::gemm::collective::StageCountAutoCarveout<static_cast<int>(sizeof(typename CollectiveEpilogue::SharedStorage))>,
    cutlass::gemm::KernelMixedTmaCpAsyncWarpSpecialized1SmSm100
  >::CollectiveOp;
using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;

using ProblemShape = typename cutlass::gemm::MoEProblemShape<Shape<int,int,int>>;
using GemmKernel = cutlass::gemm::kernel::GemmUniversal<ProblemShape, CollectiveMainloop, CollectiveEpilogue>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::device_kernel<GemmKernel>); }
