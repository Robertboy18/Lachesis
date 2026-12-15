// R5 v2: weak remote store + an even-side backlog of weak remote stores, to try to keep the
// tagged store buffered past the paired allocation's ~617-cycle latency, so a no-hand-over
// control at REAL's odd-load time can be made to go stale (separating the hand-over's ORDER
// from mere elapsed time). argv: mode spin trials backlog
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>
#define NCOLS 512
#define PAD 512
__device__ __forceinline__ unsigned saddr(const void* p){ return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r){ unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;":"=r"(x):"r"(a),"r"(r)); return x; }
__device__ __forceinline__ unsigned crank(){ unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;":"=r"(r)); return r; }
__device__ __forceinline__ unsigned smid(){ unsigned r; asm volatile("mov.u32 %0, %%smid;":"=r"(r)); return r; }
__device__ __forceinline__ void clu_sync(){ asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;":::"memory"); }
__device__ __forceinline__ unsigned long long clk(){ unsigned long long t; asm volatile("mov.u64 %0, %%clock64;":"=l"(t)); return t; }
__device__ __forceinline__ void spin(unsigned n){ unsigned long long s=clk(); while((unsigned)(clk()-s)<n){asm volatile("":::"memory");} }
__device__ __forceinline__ void wstore(unsigned a, unsigned v){ asm volatile("st.weak.shared::cluster.u32 [%0], %1;" :: "r"(a), "r"(v) : "memory"); }

__global__ void __cluster_dims__(2,1,1) __launch_bounds__(32)
kernel(int mode, unsigned spin_cyc, unsigned trials, unsigned backlog, unsigned* info, unsigned long long* ll, unsigned* dbg){
  __shared__ __align__(8) uint32_t X;
  __shared__ uint32_t pad[PAD];
  __shared__ uint32_t tbase;
  const unsigned tid=threadIdx.x, rank=crank();
  const unsigned xs=saddr(&X), pads=saddr(pad);
  const unsigned x_odd=mapa(xs,1), pad_odd=mapa(pads,1);
  if (tid==0 && rank==1 && dbg) dbg[0]=smid();
  unsigned stale=0,fresh=0; unsigned long long sum=0,mn=~0ull,mx=0;
  for (unsigned t=0;t<trials;++t){
    const unsigned tag=t+1;
    if (rank==1 && tid==0) asm volatile("st.relaxed.cta.shared::cta.u32 [%0], %1;"::"r"(xs),"r"(0u):"memory");
    clu_sync();
    unsigned long long t0=clk();
    if (mode==0){
      if (rank==0 && tid==0){ wstore(x_odd, tag); for (unsigned b=0;b<backlog;++b) wstore(pad_odd + ((b&(PAD-1))<<2), tag); }
      __syncwarp();
      if (tid<32) asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;"::"r"(saddr(&tbase)),"n"(NCOLS));
      if (rank==1){ unsigned v; unsigned long long tl=clk();
        asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];":"=r"(v):"r"(xs):"memory");
        if (tid==0){ if(v==tag)++fresh; else ++stale; unsigned long long d=tl-t0; sum+=d; mn=d<mn?d:mn; mx=d>mx?d:mx; } }
      __syncwarp();
      if (tid<32) asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;"::"r"(tbase),"n"(NCOLS));
    } else {
      if (rank==0 && tid==0){ wstore(x_odd, tag); for (unsigned b=0;b<backlog;++b) wstore(pad_odd + ((b&(PAD-1))<<2), tag); }
      if (rank==1 && tid==0){ spin(spin_cyc); unsigned v; unsigned long long tl=clk();
        asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];":"=r"(v):"r"(xs):"memory");
        if(v==tag)++fresh; else ++stale; unsigned long long d=tl-t0; sum+=d; mn=d<mn?d:mn; mx=d>mx?d:mx; }
    }
    clu_sync();
  }
  if (rank==1 && tid==0){ info[0]=stale; info[1]=fresh; ll[0]=sum; ll[1]=mn; ll[2]=mx; }
}
int main(int argc,char**argv){
  int mode=argc>1?atoi(argv[1]):0; unsigned spin_cyc=argc>2?(unsigned)strtoul(argv[2],0,0):0;
  unsigned trials=argc>3?(unsigned)strtoul(argv[3],0,0):100000u; unsigned backlog=argc>4?(unsigned)strtoul(argv[4],0,0):0;
  unsigned *info,*dbg; unsigned long long*ll;
  cudaMallocManaged(&info,8); cudaMallocManaged(&ll,24); cudaMallocManaged(&dbg,4); memset(info,0,8);memset(ll,0,24);memset(dbg,0,4);
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr,0);
  cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 4096);
  kernel<<<2,32,4096>>>(mode,spin_cyc,trials,backlog,info,ll,dbg);
  cudaError_t e=cudaGetLastError(); if(e==cudaSuccess)e=cudaDeviceSynchronize();
  if(e!=cudaSuccess){ printf("mode %d spin %u backlog %u: CUDA error: %s\nVERDICT FAULT\n",mode,spin_cyc,backlog,cudaGetErrorString(e)); return 1; }
  unsigned tot=info[0]+info[1]; double mean=tot?(double)ll[0]/tot:0;
  printf("device %s cc %d.%d (odd SM %u)\n",pr.name,pr.major,pr.minor,dbg[0]);
  printf("mode %d (%s) spin %u backlog %u: trials %u  stale %u (%.4f%%)  fresh %u  | odd-load dclk mean %.0f min %llu max %llu\n",
         mode, mode==0?"REAL paired-alloc hand-over":"CAL no hand-over", spin_cyc, backlog, tot, info[0], tot?100.0*info[0]/tot:0.0, info[1], mean, (unsigned long long)ll[1],(unsigned long long)ll[2]);
  printf("VERDICT mode %d spin %u backlog %u %s\n",mode,spin_cyc,backlog, info[0]?"STALE-SEEN":"no-stale");
  return 0;
}
