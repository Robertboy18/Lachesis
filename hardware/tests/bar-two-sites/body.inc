// body.inc: one round of each shape, included twice by test.cu with SPC "global" and "shared" (the data space).
// Every round: each thread stores k to its word of buffer k&1 (wa) before its barrier line and, after it, loads another
// thread's word of the same buffer (ra) and counts it in its arm's stale counter (sA after line A, sB after line B) if
// it is not k. Each arm's code differs before and after its barrier, so no ptxas pass can merge the two lines into one
// without changing the code around them (audit.py counts the barrier instructions per kernel in the SASS).

// line B of the call shape, in its own function (noinline: a `call` in the PTX and, unless ptxas inlines it, the SASS)
__device__ __noinline__ void siteB(unsigned k, unsigned long long ra, unsigned& v, unsigned& sB, unsigned& aux) {
  asm volatile("{\n\t.reg .pred s;\n\t"
               "add.u32 %2, %2, 3;\n\t"
               "bar.sync 0;\n\t"
               "ld." SPC ".u32 %0, [%4];\n\t"
               "setp.ne.u32 s, %0, %3;\n\t"
               "@s add.u32 %1, %1, 1;\n\t"
               "xor.b32 %2, %2, %0;\n\t}"
               : "=r"(v), "+r"(sB), "+r"(aux) : "r"(k), "l"(ra) : "memory");
}

template <int V, int N>
__device__ __forceinline__ void round_(unsigned k, unsigned site, unsigned grp, unsigned q, unsigned long long wa,
                                       unsigned long long ra, unsigned& v, unsigned& sA, unsigned& sB, unsigned& pc,
                                       unsigned& aux) {
  if constexpr (V == V_ONESITE) {   // the defined baseline: one bar.sync line for all warps
    asm volatile("{\n\t.reg .pred s;\n\t"
                 "st." SPC ".u32 [%5], %4;\n\t"
                 "bar.sync 0;\n\t"
                 "ld." SPC ".u32 %0, [%6];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "l"(wa), "l"(ra) : "memory");
  } else if constexpr (V == V_DIAMOND || V == V_SPELL || V == V_SPELLNA || V == V_NOBAR) {
    // line A: bar.sync 0; line B: bar.sync 0 (diamond), barrier.cta.sync.aligned 0 (spell), barrier.sync 0 (spellna);
    // nothing on either line (nobar, the calibration)
#define DIAMOND(LA, LB)                                                                                              \
    asm volatile("{\n\t.reg .pred p, s;\n\t"                                                                         \
                 "st." SPC ".u32 [%6], %4;\n\t"                                                                      \
                 "setp.ne.u32 p, %5, 0;\n\t"                                                                         \
                 "@p bra LB;\n\t"                                                                                    \
                 "add.u32 %3, %3, 1;\n\t"                                                                            \
                 LA                                                                                                  \
                 "ld." SPC ".u32 %0, [%7];\n\t"                                                                      \
                 "setp.ne.u32 s, %0, %4;\n\t"                                                                        \
                 "@s add.u32 %1, %1, 1;\n\t"                                                                         \
                 "bra LJ;\n"                                                                                         \
                 "LB:\n\t"                                                                                           \
                 "add.u32 %3, %3, 3;\n\t"                                                                            \
                 LB                                                                                                  \
                 "ld." SPC ".u32 %0, [%7];\n\t"                                                                      \
                 "setp.ne.u32 s, %0, %4;\n\t"                                                                        \
                 "@s add.u32 %2, %2, 1;\n\t"                                                                         \
                 "xor.b32 %3, %3, %0;\n"                                                                             \
                 "LJ:\n\t}"                                                                                          \
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra) : "memory")
    if constexpr (V == V_DIAMOND) DIAMOND("bar.sync 0;\n\t", "bar.sync 0;\n\t");
    else if constexpr (V == V_SPELL) DIAMOND("bar.sync 0;\n\t", "barrier.cta.sync.aligned 0;\n\t");
    else if constexpr (V == V_SPELLNA) DIAMOND("bar.sync 0;\n\t", "barrier.sync 0;\n\t");
    else DIAMOND("", "");
#undef DIAMOND
  } else if constexpr (V == V_LATE) {
    // calibration: line A stores before its barrier, line B after it; a load of a line-B warp's word right after the
    // barrier is then often stale, which shows the loads read early enough to see a store not yet performed
    asm volatile("{\n\t.reg .pred p, s;\n\t"
                 "setp.ne.u32 p, %5, 0;\n\t"
                 "@p bra LB;\n\t"
                 "st." SPC ".u32 [%6], %4;\n\t"
                 "add.u32 %3, %3, 1;\n\t"
                 "bar.sync 0;\n\t"
                 "ld." SPC ".u32 %0, [%7];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t"
                 "bra LJ;\n"
                 "LB:\n\t"
                 "add.u32 %3, %3, 3;\n\t"
                 "bar.sync 0;\n\t"
                 "st." SPC ".u32 [%6], %4;\n\t"
                 "ld." SPC ".u32 %0, [%7];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %2, %2, 1;\n\t"
                 "xor.b32 %3, %3, %0;\n"
                 "LJ:\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra) : "memory");
  } else if constexpr (V == V_FAR) {   // the two lines far apart in the code (about 72 SASS instructions: ptxas sinks line B's chain below its barrier)
#define MAD8(c) "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" \
                "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" \
                "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" \
                "mad.lo.u32 %3, %3, 1664525, " c ";\n\t" "mad.lo.u32 %3, %3, 1664525, " c ";\n\t"
#define MAD64(c) MAD8(c) MAD8(c) MAD8(c) MAD8(c) MAD8(c) MAD8(c) MAD8(c) MAD8(c)
    asm volatile("{\n\t.reg .pred p, s;\n\t"
                 "st." SPC ".u32 [%6], %4;\n\t"
                 "setp.ne.u32 p, %5, 0;\n\t"
                 "@p bra LB;\n\t"
                 "bar.sync 0;\n\t"
                 "ld." SPC ".u32 %0, [%7];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t"
                 MAD64("1013904223")
                 "bra LJ;\n"
                 "LB:\n\t"
                 MAD64("12345")
                 "bar.sync 0;\n\t"
                 "ld." SPC ".u32 %0, [%7];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %2, %2, 1;\n\t"
                 "xor.b32 %3, %3, %0;\n"
                 "LJ:\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra) : "memory");
#undef MAD64
#undef MAD8
  } else if constexpr (V == V_CALL) {   // line A inline, line B in a separate (noinline) function
    asm volatile("st." SPC ".u32 [%0], %1;" :: "l"(wa), "r"(k) : "memory");
    if (site) {
      siteB(k, ra, v, sB, aux);
    } else {
      asm volatile("{\n\t.reg .pred s;\n\t"
                   "bar.sync 0;\n\t"
                   "ld." SPC ".u32 %0, [%4];\n\t"
                   "setp.ne.u32 s, %0, %3;\n\t"
                   "@s add.u32 %1, %1, 1;\n\t"
                   "add.u32 %2, %2, 1;\n\t}"
                   : "=r"(v), "+r"(sA), "+r"(aux) : "r"(k), "l"(ra) : "memory");
    }
  } else if constexpr (V == V_GUARDED) {   // the litmus shape: @p bar.sync 0; @!p bar.sync 0; then common code
    asm volatile("{\n\t.reg .pred p, s;\n\t"
                 "st." SPC ".u32 [%6], %4;\n\t"
                 "setp.ne.u32 p, %5, 0;\n\t"
                 "@p bar.sync 0;\n\t"
                 "@!p bar.sync 0;\n\t"
                 "ld." SPC ".u32 %0, [%7];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra) : "memory");
  } else if constexpr (V == V_GUARDEDX) {   // the same with different guarded code after each line
    asm volatile("{\n\t.reg .pred p, s;\n\t"
                 "st." SPC ".u32 [%6], %4;\n\t"
                 "setp.ne.u32 p, %5, 0;\n\t"
                 "@p bar.sync 0;\n\t"
                 "@p ld." SPC ".u32 %0, [%7];\n\t"
                 "@p add.u32 %3, %3, 3;\n\t"
                 "@!p bar.sync 0;\n\t"
                 "@!p ld." SPC ".u32 %0, [%7];\n\t"
                 "@!p add.u32 %3, %3, 1;\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra) : "memory");
  } else if constexpr (V == V_ARRIVE) {
    // producers (site 0): store, bar.arrive B0, N, then bar.sync B1, N; consumers (site 1): bar.sync B0, N, load,
    // bar.arrive B1, N (PTX's producer/consumer example, S:26739-26746): line A is the arrive, line B the sync. Roles
    // change between rounds, so rounds alternate barriers 0/1 and 2/3: a warp's bar.arrive is never followed by another
    // instruction on the same barrier before that barrier's round has completed (S:26746-26749).
#define ARRIVE(B0, B1)                                                                                               \
    asm volatile("{\n\t.reg .pred p, s;\n\t"                                                                         \
                 "setp.ne.u32 p, %5, 0;\n\t"                                                                         \
                 "@p bra LC;\n\t"                                                                                    \
                 "st." SPC ".u32 [%6], %4;\n\t"                                                                      \
                 "bar.arrive " B0 ", %8;\n\t"                                                                        \
                 "bar.sync " B1 ", %8;\n\t"                                                                          \
                 "add.u32 %3, %3, 1;\n\t"                                                                            \
                 "bra LJ;\n"                                                                                         \
                 "LC:\n\t"                                                                                           \
                 "bar.sync " B0 ", %8;\n\t"                                                                          \
                 "ld." SPC ".u32 %0, [%7];\n\t"                                                                      \
                 "setp.ne.u32 s, %0, %4;\n\t"                                                                        \
                 "@s add.u32 %2, %2, 1;\n\t"                                                                         \
                 "bar.arrive " B1 ", %8;\n"                                                                          \
                 "LJ:\n\t}"                                                                                          \
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux) : "r"(k), "r"(site), "l"(wa), "l"(ra), "n"(N) : "memory")
    if (k & 1) ARRIVE("2", "3");
    else ARRIVE("0", "1");
#undef ARRIVE
  } else if constexpr (V == V_COUNTED) {
    // warps 0-1: bar.sync 1, 64 at two lines; warps 2..W-1: bar.sync 2, N-64 at two other lines
    asm volatile("{\n\t.reg .pred p, g, s;\n\t"
                 "st." SPC ".u32 [%7], %4;\n\t"
                 "setp.ne.u32 g, %6, 0;\n\t"
                 "setp.ne.u32 p, %5, 0;\n\t"
                 "@g bra LG;\n\t"
                 "@p bra LA;\n\t"
                 "bar.sync 1, 64;\n\t"
                 "ld." SPC ".u32 %0, [%8];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t"
                 "bra LJ;\n"
                 "LA:\n\t"
                 "add.u32 %3, %3, 3;\n\t"
                 "bar.sync 1, 64;\n\t"
                 "ld." SPC ".u32 %0, [%8];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %2, %2, 1;\n\t"
                 "bra LJ;\n"
                 "LG:\n\t"
                 "@p bra LB;\n\t"
                 "add.u32 %3, %3, 5;\n\t"
                 "bar.sync 2, %9;\n\t"
                 "ld." SPC ".u32 %0, [%8];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %1, %1, 1;\n\t"
                 "bra LJ;\n"
                 "LB:\n\t"
                 "bar.sync 2, %9;\n\t"
                 "ld." SPC ".u32 %0, [%8];\n\t"
                 "setp.ne.u32 s, %0, %4;\n\t"
                 "@s add.u32 %2, %2, 1;\n\t"
                 "xor.b32 %3, %3, %0;\n"
                 "LJ:\n\t}"
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux)
                 : "r"(k), "r"(site), "r"(grp), "l"(wa), "l"(ra), "n"(N - 64) : "memory");
  } else if constexpr (V == V_POPC || V == V_POPCNEG) {
    // bar.red.popc.u32 at two lines; popcneg (calibration) reduces !q on line B, so its count must come out wrong
#define POPC(LB)                                                                                                     \
    asm volatile("{\n\t.reg .pred p, s, q;\n\t"                                                                      \
                 "st." SPC ".u32 [%7], %5;\n\t"                                                                      \
                 "setp.ne.u32 q, %9, 0;\n\t"                                                                         \
                 "setp.ne.u32 p, %6, 0;\n\t"                                                                         \
                 "@p bra LB;\n\t"                                                                                    \
                 "bar.red.popc.u32 %4, 0, q;\n\t"                                                                    \
                 "ld." SPC ".u32 %0, [%8];\n\t"                                                                      \
                 "setp.ne.u32 s, %0, %5;\n\t"                                                                        \
                 "@s add.u32 %1, %1, 1;\n\t"                                                                         \
                 "bra LJ;\n"                                                                                         \
                 "LB:\n\t"                                                                                           \
                 "add.u32 %3, %3, 3;\n\t"                                                                            \
                 LB                                                                                                  \
                 "ld." SPC ".u32 %0, [%8];\n\t"                                                                      \
                 "setp.ne.u32 s, %0, %5;\n\t"                                                                        \
                 "@s add.u32 %2, %2, 1;\n"                                                                           \
                 "LJ:\n\t}"                                                                                          \
                 : "=r"(v), "+r"(sA), "+r"(sB), "+r"(aux), "=r"(pc)                                                  \
                 : "r"(k), "r"(site), "l"(wa), "l"(ra), "r"(q) : "memory")
    if constexpr (V == V_POPC) POPC("bar.red.popc.u32 %4, 0, q;\n\t");
    else POPC("bar.red.popc.u32 %4, 0, !q;\n\t");
#undef POPC
  }
}
