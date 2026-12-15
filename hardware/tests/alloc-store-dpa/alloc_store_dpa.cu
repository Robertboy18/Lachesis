// R5 / alloc_store_dpa (D-PA). Does the paired tcgen05 allocation's hand-over order
// the even CTA's pre-alloc remote store before the odd CTA's post-alloc load?
//
// One cluster of 2 CTAs (rank 0 = even, rank 1 = odd), one warp each. X is a word in
// the ODD CTA's shared memory. Each trial, after a barrier.cluster rendezvous (which is
// BEFORE the store, so it cannot order it):
//   REAL (mode 0): even thread0 remote-stores X_odd = tag; even warp0 tcgen05.alloc.cta_group::2;
//                  odd warp0 tcgen05.alloc.cta_group::2 (waits for the even's hand-over);
//                  odd thread0 loads X. Fresh = it read the even's tag; stale = it read the reset.
//   CAL  (mode 1): no paired allocation. even thread0 remote-stores X_odd = tag; odd thread0 spins
//                  SPIN cycles, then loads X. The only sync is the pre-barrier (before the store),
//                  so the store->load race is open: the stale load must fire. SPIN lets the odd's
//                  load be placed at the REAL program's measured odd-load time, to separate the
//                  hand-over's ORDER from mere elapsed time.
// The odd records, per trial, whether its load was stale and the clock offset of the load from a
// common post-barrier start, so the two modes' timings can be compared.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>

#define NCOLS 512
#ifndef TRIALS
#define TRIALS 100000u
#endif

__device__ __forceinline__ unsigned saddr(const void* p){ return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r){ unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;":"=r"(x):"r"(a),"r"(r)); return x; }
__device__ __forceinline__ unsigned crank(){ unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;":"=r"(r)); return r; }
__device__ __forceinline__ unsigned smid(){ unsigned r; asm volatile("mov.u32 %0, %%smid;":"=r"(r)); return r; }
__device__ __forceinline__ void clu_sync(){ asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;":::"memory"); }
__device__ __forceinline__ unsigned long long clk(){ unsigned long long t; asm volatile("mov.u64 %0, %%clock64;":"=l"(t)); return t; }
__device__ __forceinline__ void spin(unsigned n){ // data-dependent busy spin, not deleted
  unsigned long long s = clk(); while ((unsigned)(clk()-s) < n) { asm volatile("":::"memory"); } }

// returns stale count in info[0], fresh in info[1], and sums clk offsets in ll[0], min ll[1], max ll[2]
__global__ void __cluster_dims__(2,1,1) __launch_bounds__(32)
kernel(int mode, unsigned spin_cyc, unsigned trials, unsigned* info, unsigned long long* ll, unsigned* dbg){
  __shared__ __align__(8) uint32_t X;
  __shared__ uint32_t tbase;
  const unsigned tid = threadIdx.x, rank = crank();
  const unsigned xs = saddr(&X);
  const unsigned x_on_odd = mapa(xs, 1);   // the odd CTA's X, in this CTA's cluster view
  if (tid==0 && rank==1 && dbg){ dbg[0]=smid(); }
  unsigned stale=0, fresh=0; unsigned long long sum=0, mn=~0ull, mx=0;
  for (unsigned t=0; t<trials; ++t){
    const unsigned tag = t+1;             // nonzero, unique per trial
    if (rank==1 && tid==0) asm volatile("st.relaxed.cta.shared::cta.u32 [%0], %1;" :: "r"(xs), "r"(0u) : "memory"); // reset X=0 (stale marker)
    clu_sync();                           // rendezvous; the reset is published; BEFORE the store
    unsigned long long t0 = clk();
    if (mode==0){
      // REAL: even stores then allocs; odd allocs then loads.
      if (rank==0 && tid==0) asm volatile("st.relaxed.cluster.shared::cluster.u32 [%0], %1;" :: "r"(x_on_odd), "r"(tag) : "memory");
      __syncwarp();
      if (tid<32) asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(saddr(&tbase)), "n"(NCOLS));
      if (rank==1){
        unsigned v; unsigned long long tl = clk();
        asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(xs) : "memory");
        if (tid==0){ if (v==tag) ++fresh; else ++stale; unsigned long long d=tl-t0; sum+=d; mn=d<mn?d:mn; mx=d>mx?d:mx; }
      }
      __syncwarp();
      if (tid<32) asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(tbase), "n"(NCOLS));
    } else {
      // CAL: no hand-over. even stores; odd spins SPIN then loads.
      if (rank==0 && tid==0) asm volatile("st.relaxed.cluster.shared::cluster.u32 [%0], %1;" :: "r"(x_on_odd), "r"(tag) : "memory");
      if (rank==1 && tid==0){
        spin(spin_cyc);
        unsigned v; unsigned long long tl = clk();
        asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(xs) : "memory");
        if (v==tag) ++fresh; else ++stale; unsigned long long d=tl-t0; sum+=d; mn=d<mn?d:mn; mx=d>mx?d:mx;
      }
    }
    clu_sync();                           // close the trial
  }
  if (rank==1 && tid==0){ info[0]=stale; info[1]=fresh; ll[0]=sum; ll[1]=mn; ll[2]=mx; }
}

int main(int argc,char**argv){
  int mode = argc>1?atoi(argv[1]):0;
  unsigned spin_cyc = argc>2?(unsigned)strtoul(argv[2],0,0):0;
  unsigned trials = argc>3?(unsigned)strtoul(argv[3],0,0):100000u;
  unsigned *info, *dbg; unsigned long long *ll;
  cudaMallocManaged(&info,2*4); cudaMallocManaged(&ll,3*8); cudaMallocManaged(&dbg,4);
  memset(info,0,8); memset(ll,0,24); memset(dbg,0,4);
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr,0);
  cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 1024);
  kernel<<<2,32,1024>>>(mode, spin_cyc, trials, info, ll, dbg);
  cudaError_t e = cudaGetLastError(); if(e==cudaSuccess) e=cudaDeviceSynchronize();
  if(e!=cudaSuccess){ printf("device %s cc %d.%d\nmode %d spin %u: CUDA error: %s\nVERDICT FAULT\n",pr.name,pr.major,pr.minor,mode,spin_cyc,cudaGetErrorString(e)); return 1; }
  unsigned total = info[0]+info[1];
  double mean = total? (double)ll[0]/total : 0;
  printf("device %s cc %d.%d (odd SM %u)\n", pr.name, pr.major, pr.minor, dbg[0]);
  printf("mode %d (%s) spin %u: trials %u  stale %u (%.4f%%)  fresh %u  | odd-load dclk mean %.0f min %llu max %llu\n",
         mode, mode==0?"REAL paired-alloc hand-over":"CAL no hand-over", spin_cyc, total,
         info[0], total?100.0*info[0]/total:0.0, info[1], mean, (unsigned long long)ll[1], (unsigned long long)ll[2]);
  printf("VERDICT mode %d spin %u %s\n", mode, spin_cyc, info[0]? "STALE-SEEN" : "no-stale");
  return 0;
}
