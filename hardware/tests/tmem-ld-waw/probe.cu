// T1520 compile-only probe: a register, the address register or the cells of a pending tcgen05.ld written before
// tcgen05.wait::ld (ptxas may move an overwrite to another register or delete a dead load; audit.py reads, for each
// kernel, where the first write into the pending load's registers and the question's instruction wait).
//   p0 predicated mov (runtime predicate) into four destination registers   p1 selp (reads them: a true dependency)
//   p2 plain mov   p3 predicated add to the address   p4 tcgen05.st x1 to the cells   p5 a second, predicated load into
//   the same registers   p6 x64, predicated mov into six   p7 a branch-guarded mov in its own asm statement
//   p8 loop-carried: a predicated add of the carried register   p9 tcgen05.mma with D at the cells   p10 tcgen05.cp to them
//   p11 x64, unpredicated mov into six (p2 at width 64)
#include <cstdint>
#define DEV __device__ __forceinline__
struct P { unsigned* out; unsigned c, nv; };
template <int Q> __global__ void __launch_bounds__(32) p(P p) {
  __shared__ uint32_t s_ta;
  asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 32;" :: "r"((uint32_t)__cvta_generic_to_shared(&s_ta)) : "memory");
  asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  __syncwarp();
  uint32_t ta = s_ta;
  uint32_t r[64];
  for (int j = 0; j < 64; j++) r[j] = 0;
  if constexpr (Q == 0) {   // predicated mov into four destination registers before wait::ld
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "@p mov.b32 %0, %34;\n\t@p mov.b32 %7, %34;\n\t@p mov.b32 %16, %34;\n\t@p mov.b32 %31, %34;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  } else if constexpr (Q == 1) {   // selp (reads the destination: a true dependency)
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "selp.b32 %0, %34, %0, p;\n\tselp.b32 %7, %34, %7, p;\n\tselp.b32 %16, %34, %16, p;\n\tselp.b32 %31, %34, %31, p;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  } else if constexpr (Q == 2) {   // unpredicated mov
    asm volatile("{\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "mov.b32 %0, %34;\n\tmov.b32 %7, %34;\n\tmov.b32 %16, %34;\n\tmov.b32 %31, %34;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  } else if constexpr (Q == 3) {   // address register overwritten (predicated) before wait::ld
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "@p add.u32 %32, %32, %34;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]), "+r"(ta) : "r"(p.c), "r"(p.nv) : "memory");
  } else if constexpr (Q == 4) {   // the loaded cells overwritten by tcgen05.st before wait::ld
    asm volatile("{\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "tcgen05.st.sync.aligned.32x32b.x1.b32 [%32], {%34};\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\ttcgen05.wait::st.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  }
  else if constexpr (Q == 5) {   // a second, predicated tcgen05.ld into the same registers before wait::ld
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "@p tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%34];\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "+r"(r[1]), "+r"(r[2]), "+r"(r[3]), "+r"(r[4]), "+r"(r[5]), "+r"(r[6]), "+r"(r[7]), "+r"(r[8]), "+r"(r[9]), "+r"(r[10]), "+r"(r[11]), "+r"(r[12]), "+r"(r[13]), "+r"(r[14]), "+r"(r[15]), "+r"(r[16]), "+r"(r[17]), "+r"(r[18]), "+r"(r[19]), "+r"(r[20]), "+r"(r[21]), "+r"(r[22]), "+r"(r[23]), "+r"(r[24]), "+r"(r[25]), "+r"(r[26]), "+r"(r[27]), "+r"(r[28]), "+r"(r[29]), "+r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(p.c), "r"(ta + 32) : "memory");
  } else if constexpr (Q == 6) {   // x64, predicated mov into six destination registers
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %65, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x64.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,%32,%33,%34,%35,%36,%37,%38,%39,%40,%41,%42,%43,%44,%45,%46,%47,%48,%49,%50,%51,%52,%53,%54,%55,%56,%57,%58,%59,%60,%61,%62,%63}, [%64];\n\t"
      "@p mov.b32 %0, %66;\n\t@p mov.b32 %7, %66;\n\t@p mov.b32 %16, %66;\n\t@p mov.b32 %31, %66;\n\t@p mov.b32 %40, %66;\n\t@p mov.b32 %63, %66;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]), "=r"(r[32]), "=r"(r[33]), "=r"(r[34]), "=r"(r[35]), "=r"(r[36]), "=r"(r[37]), "=r"(r[38]), "=r"(r[39]), "+r"(r[40]), "=r"(r[41]), "=r"(r[42]), "=r"(r[43]), "=r"(r[44]), "=r"(r[45]), "=r"(r[46]), "=r"(r[47]), "=r"(r[48]), "=r"(r[49]), "=r"(r[50]), "=r"(r[51]), "=r"(r[52]), "=r"(r[53]), "=r"(r[54]), "=r"(r[55]), "=r"(r[56]), "=r"(r[57]), "=r"(r[58]), "=r"(r[59]), "=r"(r[60]), "=r"(r[61]), "=r"(r[62]), "+r"(r[63]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  } else if constexpr (Q == 7) {   // separate statements: the load, a branch-guarded mov, the wait
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];" : "+r"(r[0]), "+r"(r[1]), "+r"(r[2]), "+r"(r[3]), "+r"(r[4]), "+r"(r[5]), "+r"(r[6]), "+r"(r[7]), "+r"(r[8]), "+r"(r[9]), "+r"(r[10]), "+r"(r[11]), "+r"(r[12]), "+r"(r[13]), "+r"(r[14]), "+r"(r[15]), "+r"(r[16]), "+r"(r[17]), "+r"(r[18]), "+r"(r[19]), "+r"(r[20]), "+r"(r[21]), "+r"(r[22]), "+r"(r[23]), "+r"(r[24]), "+r"(r[25]), "+r"(r[26]), "+r"(r[27]), "+r"(r[28]), "+r"(r[29]), "+r"(r[30]), "+r"(r[31]) : "r"(ta) : "memory");
    if (p.c) asm volatile("mov.b32 %0, %1;" : "+r"(r[0]) : "r"(p.nv) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
  } else if constexpr (Q == 8) {   // loop-carried: each iteration's load into r, then a predicated add of the carried r[0] before the wait
    for (unsigned i = 0; i < p.c; i++) {
      asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
        "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
        "@p add.u32 %0, %0, %34;\n\t"
        "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "+r"(r[1]), "+r"(r[2]), "+r"(r[3]), "+r"(r[4]), "+r"(r[5]), "+r"(r[6]), "+r"(r[7]), "+r"(r[8]), "+r"(r[9]), "+r"(r[10]), "+r"(r[11]), "+r"(r[12]), "+r"(r[13]), "+r"(r[14]), "+r"(r[15]), "+r"(r[16]), "+r"(r[17]), "+r"(r[18]), "+r"(r[19]), "+r"(r[20]), "+r"(r[21]), "+r"(r[22]), "+r"(r[23]), "+r"(r[24]), "+r"(r[25]), "+r"(r[26]), "+r"(r[27]), "+r"(r[28]), "+r"(r[29]), "+r"(r[30]), "+r"(r[31]) : "r"(ta), "r"(i & 1), "r"(p.nv) : "memory");
    }
  }
  else if constexpr (Q == 9) {   // tcgen05.mma whose D is the loaded cells, before wait::ld
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %33, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "tcgen05.mma.cta_group::1.kind::f16 [%32], %34, %34, %35, p;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "=r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "=r"(r[31]) : "r"(ta), "r"(p.c), "l"((unsigned long long)p.nv), "r"(0x08100010u) : "memory");
  } else if constexpr (Q == 10) {   // tcgen05.cp into the loaded cells, before wait::ld
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n\t"
      "tcgen05.cp.cta_group::1.128x256b [%32], %33;\n\t"
      "tcgen05.wait::ld.sync.aligned;" : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "=r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "=r"(r[31]) : "r"(ta), "l"((unsigned long long)p.nv) : "memory");
  } else if constexpr (Q == 11) {   // x64, unpredicated mov into six destination registers
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %65, 0;\n\t"
      "tcgen05.ld.sync.aligned.32x32b.x64.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,%32,%33,%34,%35,%36,%37,%38,%39,%40,%41,%42,%43,%44,%45,%46,%47,%48,%49,%50,%51,%52,%53,%54,%55,%56,%57,%58,%59,%60,%61,%62,%63}, [%64];\n\t"
      "mov.b32 %0, %66;\n\tmov.b32 %7, %66;\n\tmov.b32 %16, %66;\n\tmov.b32 %31, %66;\n\tmov.b32 %40, %66;\n\tmov.b32 %63, %66;\n\t"
      "tcgen05.wait::ld.sync.aligned;\n\t}" : "+r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "+r"(r[7]), "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]), "+r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]), "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "+r"(r[31]), "=r"(r[32]), "=r"(r[33]), "=r"(r[34]), "=r"(r[35]), "=r"(r[36]), "=r"(r[37]), "=r"(r[38]), "=r"(r[39]), "+r"(r[40]), "=r"(r[41]), "=r"(r[42]), "=r"(r[43]), "=r"(r[44]), "=r"(r[45]), "=r"(r[46]), "=r"(r[47]), "=r"(r[48]), "=r"(r[49]), "=r"(r[50]), "=r"(r[51]), "=r"(r[52]), "=r"(r[53]), "=r"(r[54]), "=r"(r[55]), "=r"(r[56]), "=r"(r[57]), "=r"(r[58]), "=r"(r[59]), "=r"(r[60]), "=r"(r[61]), "=r"(r[62]), "+r"(r[63]) : "r"(ta), "r"(p.c), "r"(p.nv) : "memory");
  }
  for (int j = 0; j < (Q == 6 || Q == 11 ? 64 : 32); j++) p.out[threadIdx.x * 64 + j] = r[j] + (Q == 3 ? ta : 0);
  asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 32;" :: "r"(ta) : "memory");
}
template __global__ void p<0>(P); template __global__ void p<1>(P); template __global__ void p<2>(P);
template __global__ void p<3>(P); template __global__ void p<4>(P);
template __global__ void p<5>(P); template __global__ void p<6>(P); template __global__ void p<7>(P); template __global__ void p<8>(P);
template __global__ void p<9>(P); template __global__ void p<10>(P); template __global__ void p<11>(P);
