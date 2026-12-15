// micro80.cu: how cp.async.mbarrier.arrive (with and without .noinc) lowers on sm_80; compiled only
__global__ void k(const unsigned* g, unsigned* o, int n) {
  __shared__ __align__(8) unsigned long long mb; __shared__ unsigned d[64];
  unsigned m = (unsigned)__cvta_generic_to_shared(&mb);
  if (threadIdx.x == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 2;" :: "r"(m));
  __syncthreads();
  if (threadIdx.x == 0) {
#pragma unroll 1
    for (int j = 0; j < n; ++j) {
      asm volatile("cp.async.ca.shared.global [%0], [%1], 4;" :: "r"((unsigned)__cvta_generic_to_shared(&d[j])), "l"(__cvta_generic_to_global(g + j)) : "memory");
      asm volatile("cp.async.mbarrier.arrive.shared::cta.b64 [%0];" :: "r"(m) : "memory");
    }
    asm volatile("cp.async.mbarrier.arrive.noinc.shared::cta.b64 [%0];" :: "r"(m) : "memory");
    unsigned long long t; asm volatile("mbarrier.arrive.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(m) : "memory");
    o[0] = (unsigned)(t >> 32);
  }
}
