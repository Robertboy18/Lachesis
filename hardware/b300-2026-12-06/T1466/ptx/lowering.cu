__global__ void k(unsigned* p, int v) {
  extern __shared__ unsigned long long b[];
  asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"((unsigned)__cvta_generic_to_shared(b)) : "memory");
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
#ifdef FULL
  asm volatile("fence.acq_rel.cluster;" ::: "memory");
#else
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
#endif
  asm volatile("barrier.cluster.arrive.relaxed.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");
}
