// Restage<Op, S, Sch, Acc>: a CUTLASS sm100 mainloop collective built by its CollectiveBuilder, with the three ring
// depths of its dispatch policy replaced: the A/B ring (Stages), the CLC response ring (SchedulerPipelineStageCount) and
// the accumulator ring (AccumulatorPipelineStageCount). Every other template argument is the builder's. The depths are
// free template parameters of the policy (cutlass/gemm/dispatch_policy.hpp:1099-1113 and the mixed TMA/cp.async policy);
// the twins set each to 2, the smallest depth whose index still wraps, so a short run wraps every ring.
#pragma once
#include "cutlass/gemm/dispatch_policy.hpp"
#include "cutlass/gemm/collective/collective_mma.hpp"

template <class Op, int S, int Sch, int Acc> struct Restage;

template <int S, int Sch, int Acc, int S0, int Sch0, int Acc0, class Cluster, class Arch, class... Rest>
struct Restage<cutlass::gemm::collective::CollectiveMma<
                   cutlass::gemm::MainloopSm100TmaUmmaWarpSpecialized<S0, Sch0, Acc0, Cluster, Arch>, Rest...>,
               S, Sch, Acc> {
  using type = cutlass::gemm::collective::CollectiveMma<
      cutlass::gemm::MainloopSm100TmaUmmaWarpSpecialized<S, Sch, Acc, Cluster, Arch>, Rest...>;
};

template <int S, int Sch, int Acc, int S0, int Sch0, int Acc0, class Cluster, class Arch, class... Rest>
struct Restage<cutlass::gemm::collective::CollectiveMma<
                   cutlass::gemm::MainloopSm100UmmaMixedTmaCpAsyncWarpSpecialized<S0, Sch0, Acc0, Cluster, Arch>, Rest...>,
               S, Sch, Acc> {
  using type = cutlass::gemm::collective::CollectiveMma<
      cutlass::gemm::MainloopSm100UmmaMixedTmaCpAsyncWarpSpecialized<S, Sch, Acc, Cluster, Arch>, Rest...>;
};

template <class Op, int S, int Sch, int Acc> using Restage_t = typename Restage<Op, S, Sch, Acc>::type;
