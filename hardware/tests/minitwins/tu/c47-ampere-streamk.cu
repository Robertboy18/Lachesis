// c47-ampere-streamk mini twin: CUTLASS v4.8.0 (098de2a6) examples/47_ampere_gemm_universal_streamk/
// ampere_gemm_universal_streamk.cu, DeviceGemmStreamK (f16 row-major A, B, C/D, f16 accumulate, LinearCombination,
// ThreadblockSwizzleStreamK, mma.sync 16x8x16, cp.async multistage), its types unchanged except:
//   ThreadblockShape 128x128x32 -> 64x64x32 and WarpShape 64x64x32 -> 32x32x32: the same 2x2 warps (128 threads) on a
//     quarter of the tile; 64x64x32 with 2x2 warps is one of CUTLASS's generated Sm80 f16 tensor-op tiles.
//   NumStages 4 -> 3, the smallest depth of the multistage (cp.async) mainloop.
// The kernel is cutlass::Kernel2<GemmKernel>, as in the corpus PTX (whose module also held the basic split-K instance).
// Target: build.sh compiles this twin and its 64x64x320 split launch params against CUTLASS v4.8.0 (production's revision,
// derived from cutlass-91843b7-include.tar.xz and hash-verified) for sm_103a; the production PTX is .target sm_80 (the Sm80
// paths are the same source, guarded by __CUDA_ARCH__ >= 800).
#include "cutlass/cutlass.h"
#include "cutlass/device_kernel.h"
#include "cutlass/gemm/device/gemm_universal.h"

using         ElementA    = cutlass::half_t;
using         LayoutA     = cutlass::layout::RowMajor;
constexpr int AlignmentA  = 128 / cutlass::sizeof_bits<ElementA>::value;
using         ElementB    = cutlass::half_t;
using         LayoutB     = cutlass::layout::RowMajor;
constexpr int AlignmentB  = 128 / cutlass::sizeof_bits<ElementB>::value;
using         ElementC    = cutlass::half_t;
using         LayoutC     = cutlass::layout::RowMajor;
constexpr int AlignmentC  = 128 / cutlass::sizeof_bits<ElementC>::value;
using ElementAccumulator  = cutlass::half_t;
using ArchTag             = cutlass::arch::Sm80;
using OperatorClass       = cutlass::arch::OpClassTensorOp;
using ThreadblockShape    = cutlass::gemm::GemmShape<64, 64, 32>;
using WarpShape           = cutlass::gemm::GemmShape<32, 32, 32>;
using InstructionShape    = cutlass::gemm::GemmShape<16, 8, 16>;
constexpr int NumStages   = 3;

using EpilogueOp = cutlass::epilogue::thread::LinearCombination<ElementC, AlignmentC, ElementAccumulator, ElementAccumulator>;

using DeviceGemmStreamK = cutlass::gemm::device::GemmUniversal<
    ElementA, LayoutA, ElementB, LayoutB, ElementC, LayoutC, ElementAccumulator,
    OperatorClass, ArchTag, ThreadblockShape, WarpShape, InstructionShape, EpilogueOp,
    cutlass::gemm::threadblock::ThreadblockSwizzleStreamK, NumStages, AlignmentA, AlignmentB>;

void const* twin_kernel() { return reinterpret_cast<void const*>(&cutlass::Kernel2<typename DeviceGemmStreamK::GemmKernel>); }
