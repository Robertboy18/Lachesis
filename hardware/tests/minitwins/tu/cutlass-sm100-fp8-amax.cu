// cutlass-sm100-fp8-amax mini twin: the corpus TU (<work>/corpus/cutlass-sm100-fp8-amax/tu.cu, the configuration of
// CUTLASS v4.8.1 test/unit/gemm/device/sm100_tensorop_gemm/extra_tests/sm100_gemm_f8_f8_f8_tensor_op_f32_bias_gelu_amax_aux.cu:65-115:
// e4m3 x e4m3 -> e4m3, f32 accumulate, ScaledLinCombPerRowBiasEltActAmaxAux<ReLU>, uint1b_t aux, f16 bias, amax by
// atomic maximum), its types unchanged except:
//   MmaTileShape 128x128x128 -> 128x16x128: N only; M stays 128, so the 1-bit aux keeps whole 128-element vectors along M
//     (column-major) and the epilogue keeps its TMEM lane layout.
//   Epilogue tile Auto -> 128x8: with N=16 Auto gives one 128x16 subtile per tile, and the builder sets the TMA-store
//     ring's depth to min(subtiles, 2) (cutlass/epilogue/collective/builders/sm100_builder.inl:1113-1115), so the store
//     ring would stop wrapping; two 128x8 subtiles per tile keep it at depth 2.
//   Ring depths A/B 6 -> 2, CLC response 2 -> 2, accumulator 4 -> 2 (restage.hpp).
#include "cutlass/cutlass.h"
#include "cute/tensor.hpp"
#include "cutlass/numeric_types.h"
#include "cutlass/device_kernel.h"
#include "cutlass/gemm/kernel/gemm_universal.hpp"
#include "cutlass/gemm/collective/collective_builder.hpp"
#include "cutlass/epilogue/collective/collective_builder.hpp"
#include "cutlass/epilogue/fusion/operations.hpp"
#include "cutlass/epilogue/thread/activation.h"
#include "restage.hpp"

using namespace cute;

using LayoutA = cutlass::layout::RowMajor;
using LayoutB = cutlass::layout::ColumnMajor;
using LayoutC = cutlass::layout::ColumnMajor;
using ElementA = cutlass::float_e4m3_t;
using ElementB = cutlass::float_e4m3_t;
using ElementC = cutlass::float_e4m3_t;
using ElementD = cutlass::float_e4m3_t;
using ElementAccumulator = float;
using ElementCompute = float;
using ElementBias = cutlass::half_t;
using ElementAmax = float;
using ElementAux = cutlass::uint1b_t;
using MmaTileShape = Shape<_128,_16,Int<128 / sizeof(ElementA)>>;
using ClusterShape = Shape<_1,_1,_1>;

using EpilogueSchedule = cutlass::epilogue::TmaWarpSpecialized1Sm;
using FusionOperation = cutlass::epilogue::fusion::ScaledLinCombPerRowBiasEltActAmaxAux<
    LayoutC, cutlass::epilogue::thread::ReLU, ElementD, ElementCompute, ElementAux, ElementAmax, ElementBias>;
using CollectiveEpilogue = typename cutlass::epilogue::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    MmaTileShape, ClusterShape,
    Shape<_128,_8>,
    ElementAccumulator, ElementCompute,
    ElementC, LayoutC, 16 / sizeof(ElementC),
    ElementD, LayoutC, 16 / sizeof(ElementD),
    EpilogueSchedule,
    FusionOperation
  >::CollectiveOp;

using MainloopSchedule = cutlass::gemm::KernelTmaWarpSpecialized1SmSm100;
using BuiltMainloop = typename cutlass::gemm::collective::CollectiveBuilder<
    cutlass::arch::Sm100, cutlass::arch::OpClassTensorOp,
    ElementA, LayoutA, 16 / sizeof(ElementA),
    ElementB, LayoutB, 16 / sizeof(ElementB),
    ElementAccumulator,
    MmaTileShape, ClusterShape,
    cutlass::gemm::collective::StageCountAutoCarveout<static_cast<int>(sizeof(typename CollectiveEpilogue::SharedStorage))>,
    MainloopSchedule
  >::CollectiveOp;
using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;

using GemmKernel = cutlass::gemm::kernel::GemmUniversal<
    Shape<int,int,int,int>,
    CollectiveMainloop,
    CollectiveEpilogue
>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::device_kernel<GemmKernel>); }
