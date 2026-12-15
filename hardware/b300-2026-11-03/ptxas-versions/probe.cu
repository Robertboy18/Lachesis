// Lowering probe, compile only: an mbarrier query, an optional fence, then the same thread's bulk copy that
// completes the phase; the query's answer is consumed only after the copy's wait. ROW selects the query and
// fence. Used to see whether a ptxas version orders the query's answer before the copy.
#include <cstdint>
#include <cuda_runtime.h>

#define RELAXED_TEST "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 p, [%2], 0;\n"
#define DEFAULT_TEST "mbarrier.test_wait.parity.shared::cta.b64 p, [%2], 0;\n"
#if ROW == 0
#define QUERY RELAXED_TEST
#define MID ""
#elif ROW == 1
#define QUERY RELAXED_TEST
#define MID "fence.acquire.cta;\n"
#elif ROW == 2
#define QUERY RELAXED_TEST
#define MID "fence.acq_rel.cta;\n"
#elif ROW == 3
#define QUERY DEFAULT_TEST
#define MID ""
#elif ROW == 4
#define QUERY "mbarrier.try_wait.parity.shared::cta.b64 p, [%2], 0;\n"
#define MID ""
#elif ROW == 5
#define QUERY RELAXED_TEST
#define MID "fence.acquire.cluster;\n"
#elif ROW == 6
#define QUERY RELAXED_TEST
#define MID "fence.sc.cta;\n"
#elif ROW == 7
#define QUERY RELAXED_TEST
#define MID "fence.acquire.gpu;\n"
#elif ROW == 8
#define QUERY "mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 p, [%2], 0;\n"
#define MID ""
#elif ROW == 9
#define QUERY "mbarrier.test_wait.parity.acquire.cluster.shared::cta.b64 p, [%2], 0;\n"
#define MID ""
#elif ROW == 10
#define QUERY DEFAULT_TEST
#define MID "fence.acq_rel.cta;\n"
#elif ROW == 11
#define QUERY DEFAULT_TEST
#define MID "fence.sc.cta;\n"
#endif

__global__ void __cluster_dims__(1, 1, 1) probe(const int4* src, unsigned* out) {
  __shared__ alignas(16) int4 dst[1];
  __shared__ alignas(8) unsigned long long bar;
  const unsigned b = static_cast<unsigned>(__cvta_generic_to_shared(&bar));
  const unsigned d = static_cast<unsigned>(__cvta_generic_to_shared(dst));
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(b) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  __syncthreads();
  if (threadIdx.x == 0) {
    unsigned early, done;
    asm volatile("{ .reg .pred p, q;\n"
                 "mbarrier.arrive.expect_tx.shared::cta.b64 _, [%2], 16;\n"
                 QUERY MID
                 "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%3], [%4], 16, [%2];\n"
                 "probe_wait: mbarrier.try_wait.parity.shared::cta.b64 q, [%2], 0;\n"
                 "@!q bra probe_wait;\n"
                 "selp.u32 %0, 1, 0, p; selp.u32 %1, 1, 0, q; }"
                 : "=r"(early), "=r"(done) : "r"(b), "r"(d), "l"(src) : "memory");
    out[0] = early + 2 * done;
  }
}
