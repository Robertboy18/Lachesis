// cutlass-handback: CUTLASS's paired (2x1SM) GEMM accumulator hand-back, as SGLang's FP8 matmul compiles it
// (sgl-fp8-gemm sg1-m256.ptx: epilogue tcgen05.ld x32 at :2266 and :2411, tcgen05.wait::ld :2416, default remote
// mbarrier.arrive.shared::cluster on the even CTA's EMPTY through `addr & 0xFEFFFFFF` :2421-2423; the MMA warp's
// try_wait.parity.shared::cta loop :1646, then tcgen05.mma.cta_group::2.kind::f8f6f4 :1727; no tcgen05.fence anywhere).
// Source: CUTLASS 57e3cfb, epilogue/collective/sm100_epilogue_tma_warpspecialized.hpp:880-889 (copy, fence_view_async_tmem_load,
// acc_pipeline.consumer_release), pipeline/sm100_pipeline.hpp:242-276 (PipelineUmmaAsync::consumer_release_2x1SM),
// arch/barrier.h:870-883 (umma_arrive_2x1SM_sm0), gemm/collective/sm100_mma_warpspecialized.hpp:675 (producer_acquire).
// T936's harness (T500's, c70's hand-back) with SGLang's MMA kind, load shape, address form and wait hint. B300 only.
//   Leader (rank 0) warp 0 lane 0: tile t, stage s = t % 2, round k = t / 2: wait ACC_EMPTY[s] (round k-1's hand-back),
//     issue n = (k & 3) + 1 paired M256 N128 K32 kind::f8f6f4 MMAs (e4m3 1.0 inputs, f32 D, the first overwriting),
//     so every cell of stage s holds 32n, and commit multicast to both CTAs' ACC_FULL[s].
//   Both CTAs' warps 4-7 (one TMEM lane per thread): wait ACC_FULL[s]; four tcgen05.ld.32x32b.x32 of the stage's 128
//     columns, each consumed through its registers before the next (no wait::ld between, as SGLang), then the mode's
//     hand-back (256 arrivals on the leader's ACC_EMPTY[s]); the last load's registers are checked after the arrive.
// Modes (compile-time):
//   0 Q  CUTLASS/SGLang: no fence; wait::ld, default (.release.cta) arrive; leader .acquire.cta wait, no fence.
//   1 F1 PTX's canonical pattern (S:41343-41361): epilogue after-fence; wait::ld, before-fence, arrive.relaxed.cluster;
//        leader try_wait.relaxed.cluster, after-fence.
//   2 F2 Q with .release.cluster arrive and .acquire.cluster wait, both tcgen05 fences.
//   3 C0 control: hand-back before the first load, 4096-cycle spin, then the four loads (the hand-back covers no read).
//   4 C1 control (T936 mode 6's form): hand-back before the last load, 4096-cycle spin, then the last load.
//   5 P  Q with the arrive before wait::ld (the last load pending at the arrive; T512's open question).
// Output per mode: values differing from the tile's expected 32n, those equal to the next round's value, values checked.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
constexpr int TILES = 256, STAGES = 2;
constexpr int DYN = 160 * 1024;   // forces one CTA per SM
#define CK(x) do { cudaError_t e=(x); if(e!=cudaSuccess){printf("CUDA_ERROR %s line %d\n",cudaGetErrorString(e),__LINE__);return 1;} } while(0)
__device__ __forceinline__ uint32_t sa(const void* p){return (uint32_t)__cvta_generic_to_shared(p);}
// K-major, no swizzle: 8-row x 16-byte core matrices, LBO 128 B (K), SBO 256 B (M/N); 128 rows x 32 bytes = K32 e4m3.
__device__ __forceinline__ uint64_t desc(uint32_t p){return ((p&0x3ffffu)>>4)|(uint64_t(128>>4)<<16)|(uint64_t(256>>4)<<32)|(uint64_t(1)<<46);}
// CUTLASS ClusterBarrier::wait (barrier.h:405-425): default .acquire.cta, suspend-time hint 0x989680.
__device__ __forceinline__ void wait_cutlass(uint32_t b,uint32_t par){
  asm volatile("{.reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.shared::cta.b64 P1,[%0],%1,%2; @P1 bra DONE; bra LAB_WAIT; DONE: }"
    ::"r"(b),"r"(par),"r"(0x989680u):"memory");
}
__device__ __forceinline__ void wait_relaxed_cluster(uint32_t b,uint32_t par){
  asm volatile("{.reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 P1,[%0],%1,%2; @P1 bra DONE; bra LAB_WAIT; DONE: }"
    ::"r"(b),"r"(par),"r"(0x989680u):"memory");
}
__device__ __forceinline__ void wait_acquire_cluster(uint32_t b,uint32_t par){
  asm volatile("{.reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 P1,[%0],%1,%2; @P1 bra DONE; bra LAB_WAIT; DONE: }"
    ::"r"(b),"r"(par),"r"(0x989680u):"memory");
}
__device__ __forceinline__ void ld32(uint32_t a,uint32_t* r){
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"
    "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31},[%32];"
    :"=r"(r[0]),"=r"(r[1]),"=r"(r[2]),"=r"(r[3]),"=r"(r[4]),"=r"(r[5]),"=r"(r[6]),"=r"(r[7]),
     "=r"(r[8]),"=r"(r[9]),"=r"(r[10]),"=r"(r[11]),"=r"(r[12]),"=r"(r[13]),"=r"(r[14]),"=r"(r[15]),
     "=r"(r[16]),"=r"(r[17]),"=r"(r[18]),"=r"(r[19]),"=r"(r[20]),"=r"(r[21]),"=r"(r[22]),"=r"(r[23]),
     "=r"(r[24]),"=r"(r[25]),"=r"(r[26]),"=r"(r[27]),"=r"(r[28]),"=r"(r[29]),"=r"(r[30]),"=r"(r[31]):"r"(a):"memory");
}
__device__ __forceinline__ void wait_ld(){asm volatile("tcgen05.wait::ld.sync.aligned;":::"memory");}
__device__ __forceinline__ void tc_before(){asm volatile("tcgen05.fence::before_thread_sync;":::"memory");}
__device__ __forceinline__ void tc_after(){asm volatile("tcgen05.fence::after_thread_sync;":::"memory");}
// The hand-back's arrive at `ea` (the even CTA's EMPTY word, umma_arrive_2x1SM_sm0's masked address).
template<int MODE>
__device__ __forceinline__ void arrive(uint32_t ea){
  if(MODE==1){tc_before();asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];"::"r"(ea):"memory");}
  else if(MODE==2){tc_before();asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];"::"r"(ea):"memory");}
  else asm volatile("{\n\tmbarrier.arrive.shared::cluster.b64 _, [%0];\n\t}"::"r"(ea):"memory");
}
__device__ __forceinline__ void spin(){const long long t0=clock64(); while(clock64()-t0<4096){}}
template<int MODE>
__global__ void __cluster_dims__(2,1,1) __launch_bounds__(256,1) kern(unsigned long long* out){
  extern __shared__ __align__(1024) unsigned char dyn[];
  uint32_t* ops=(uint32_t*)(dyn);           // opA 4 KiB, opB 4 KiB: 128 rows x 32 bytes each, e4m3 1.0 (0x38)
  __shared__ __align__(8) unsigned long long full[STAGES],empty[STAGES];
  __shared__ uint32_t tslot;
  __shared__ unsigned long long bad,next,seen;
  const uint32_t tid=threadIdx.x, warp=tid>>5;
  uint32_t rank;asm volatile("mov.u32 %0,%%cluster_ctarank;":"=r"(rank));
  for(uint32_t i=tid;i<2048;i+=256)ops[i]=0x38383838u;
  if(tid==0){
    bad=0;next=0;seen=0;
    for(int s=0;s<STAGES;++s){
      asm volatile("mbarrier.init.shared::cta.b64 [%0],1;"::"r"(sa(&full[s])):"memory");
      asm volatile("mbarrier.init.shared::cta.b64 [%0],256;"::"r"(sa(&empty[s])):"memory");
    }
    asm volatile("fence.mbarrier_init.release.cluster;":::"memory");
  }
  asm volatile("fence.proxy.async.shared::cta;":::"memory");
  __syncthreads();
  if(warp==0){
    asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0],%1;"::"r"(sa(&tslot)),"r"((uint32_t)(STAGES*128)):"memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;":::"memory");
  }
  tc_before();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;":::"memory");
  tc_after();
  const uint32_t tbase=tslot;
  if(rank==0 && tid==0){                    // the MMA thread
    const uint64_t ad=desc(sa(ops)),bd=desc(sa(ops+1024));
    const uint32_t idesc=0x10200010u;       // kind::f8f6f4: f32 D, E4M3 A and B, N128, M256
    for(int t=0;t<TILES;++t){
      const int s=t%STAGES,k=t/STAGES;
      if(t>=STAGES){
        const uint32_t par=(uint32_t)((k-1)&1);
        if(MODE==1)wait_relaxed_cluster(sa(&empty[s]),par);
        else if(MODE==2)wait_acquire_cluster(sa(&empty[s]),par);
        else wait_cutlass(sa(&empty[s]),par);
        if(MODE==1||MODE==2)tc_after();
      }
      const uint32_t acc=tbase+(uint32_t)(s*128);
      const int n=(k&3)+1;
      for(int kk=0;kk<n;++kk)
        asm volatile("{.reg .pred p; setp.ne.u32 p,%4,0; tcgen05.mma.cta_group::2.kind::f8f6f4 [%0],%1,%2,%3,p;}"
          ::"r"(acc),"l"(ad),"l"(bd),"r"(idesc),"r"((uint32_t)kk):"memory");
      asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0],%1;"
        ::"r"(sa(&full[s])),"h"((unsigned short)3):"memory");
    }
    for(int t=TILES-STAGES;t<TILES;++t)wait_cutlass(sa(&empty[t%STAGES]),(uint32_t)((t/STAGES)&1));
  }
  if(warp>=4){                              // the epilogue, both CTAs
    const uint32_t q=warp&3;
    unsigned long long mybad=0,mynext=0,myseen=0;
    for(int t=0;t<TILES;++t){
      const int s=t%STAGES,k=t/STAGES;
      const uint32_t want=__float_as_uint(32.0f*(float)((k&3)+1));
      const uint32_t nxt=__float_as_uint(32.0f*(float)(((k+1)&3)+1));
      wait_cutlass(sa(&full[s]),(uint32_t)(k&1));
      if(MODE==1||MODE==2)tc_after();
      const uint32_t ea=sa(&empty[s])&0xFEFFFFFFu;   // umma_arrive_2x1SM_sm0 (Sm100MmaPeerBitMask)
      const uint32_t base=tbase+((q*32u)<<16)+(uint32_t)(s*128);
      if(MODE==3){arrive<MODE>(ea);spin();}
      uint32_t r[32];
      #pragma unroll
      for(int c=0;c<4;++c){
        if(MODE==4&&c==3){arrive<MODE>(ea);spin();}
        ld32(base+(uint32_t)(c*32),r);
        if(c<3){                            // consumed through its registers, no wait::ld (S:41399-41401)
          #pragma unroll
          for(int j=0;j<32;++j){mybad+=(r[j]!=want);mynext+=(r[j]==nxt);}
          myseen+=32;
        }
      }
      if(MODE==5){arrive<MODE>(ea);wait_ld();}
      else{wait_ld();if(MODE!=3&&MODE!=4)arrive<MODE>(ea);}
      #pragma unroll
      for(int j=0;j<32;++j){mybad+=(r[j]!=want);mynext+=(r[j]==nxt);}
      myseen+=32;
    }
    atomicAdd(&bad,mybad);atomicAdd(&next,mynext);atomicAdd(&seen,myseen);
  }
  tc_before();
  __syncthreads();
  if(tid==0){atomicAdd(&out[0],bad);atomicAdd(&out[1],next);atomicAdd(&out[2],seen);}
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;":::"memory");
  tc_after();
  if(warp==0)asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0,%1;"::"r"(tbase),"r"((uint32_t)(STAGES*128)):"memory");
}
template<int MODE>
static int run(int clusters,int launches,unsigned long long* d,const char* name){
  CK(cudaFuncSetAttribute(kern<MODE>,cudaFuncAttributeMaxDynamicSharedMemorySize,DYN));
  unsigned long long h[3]={0,0,0},tb=0,tn=0,ts=0;
  for(int l=0;l<launches;++l){
    CK(cudaMemset(d,0,3*sizeof(unsigned long long)));
    kern<MODE><<<clusters*2,256,DYN>>>(d);
    CK(cudaGetLastError());CK(cudaDeviceSynchronize());
    CK(cudaMemcpy(h,d,3*sizeof(unsigned long long),cudaMemcpyDeviceToHost));
    tb+=h[0];tn+=h[1];ts+=h[2];
  }
  printf("mode=%d %-46s mismatched=%llu next_round=%llu checked=%llu\n",MODE,name,tb,tn,ts);
  fflush(stdout);
  return 0;
}
int main(int argc,char** argv){
  const char* tag=argc>1?argv[1]:"build";
  const int launches=argc>2?atoi(argv[2]):12;
  cudaDeviceProp p;CK(cudaGetDeviceProperties(&p,0));
  if(p.major<10){printf("SKIP requires Blackwell tcgen05\n");return 0;}
  const int clusters=p.multiProcessorCount/2;
  unsigned long long* d;CK(cudaMalloc(&d,3*sizeof(unsigned long long)));
  printf("%s device=%s clusters=%d tiles=%d stages=%d launches=%d\n",tag,p.name,clusters,TILES,STAGES,launches);
  for(int rep=0;rep<2;++rep){
    if(run<3>(clusters,launches,d,"C0 control: hand-back before the loads"))return 1;
    if(run<4>(clusters,launches,d,"C1 control: hand-back before the last load"))return 1;
    if(run<0>(clusters,launches,d,"Q  CUTLASS: default arrive, no fences"))return 1;
    if(run<5>(clusters,launches,d,"P  Q with the arrive before wait::ld"))return 1;
    if(run<1>(clusters,launches,d,"F1 PTX canonical: fences, relaxed.cluster"))return 1;
    if(run<2>(clusters,launches,d,"F2 fences, release/acquire.cluster"))return 1;
  }
  CK(cudaFree(d));return 0;
}
