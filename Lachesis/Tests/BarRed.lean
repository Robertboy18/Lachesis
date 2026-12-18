import Tools.Runner

/-!
# `bar.red` and `barrier.red`, decided on programs

The CTA barrier's reduction form (`BarForm.red`, `Step.lean`'s `.bar` arm) decided through the checker
(`Runner.summary`: the faults found and whether the outcome is admitted) on a program on each side of each rule; each
theorem's doc names the wrong reading its program separates. The rules:

* each lane's arrival carries its predicate, `{!}c`, 1 or 0, and the phase's reduction combines the predicates of the
  threads that arrive, not 32 per warp (`Upd.bar`, `BarState.arrive`; S:26724–26732, T894);
* a completed phase's result is kept (`BarState.done`), and each wait of the phase writes it, whichever later state it
  reads (`Val.result`; S:26725–26727);
* a phase's form is its count and reduction: `.red` beside `.sync` or `.arrive`, or beside another operation, in one
  phase is undefined (S:26749–26750; D-REDOP), while separate phases mix (S:26709–26710, T896);
* `.red` orders memory as `.sync` does (`barEvs`; S:7273–7274, S:26712–26716), and its count is `.sync`'s
  (`Env.barCount`; T894).

The texts are those of `litmus/collectives/bar-red-*`, inline because the build refuses a reader of files the
lakefile does not list, and two more (`red_beside_arrive`, `red_zero_count`). A wrong reading's verdict is read off
its rule, not run.
-/

namespace Lachesis.BarRed

open Runner

def orOther : String :=
  "name bar.red.or.pred over two warps: thread 32's true predicate reaches thread 0, whose result is true\nrecords T896 T900; hardware/index/collectives.md:5; PTX S:26724-26732\nstatus HW+ · B A H (T896: an OR phase of barrier.red at count 96 with only thread 95 true answered true at thread 0 in every CTA; T900: 32 alternating AND then OR phases, every answer right)\nnote A simplification of T896's OR phase: bar.red (barrier.red.aligned, S:26755-26757) on barrier 0 with no count, one listed lane per warp, so the phase counts the CTA's two warps (S:26693-26694). Thread 0's predicate is false, thread 32's true; thread 0 stores its result. A reduction over the arriving warp alone gives thread 0 false.\nexpect allowed\nprogram clean\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 32;\n  bar.red.or.pred %p1, 0, %p0;\n  selp.u32 %r1, 1, 0, %p1;\n  @!%p0 st.global.u32 [out], %r1;\nthread 0 32\n  bra W;\nfinal out = 1\n"

/-- Thread 0's predicate is false and thread 32's, in the other warp, true; each lane's arrival carries its predicate
(`Upd.bar`) and the phase's reduction is `.or 1` over both (`BarState.arrive`), which every wait of the phase reads
(`Val.result`): clean, thread 0's 1 admitted (`litmus/collectives/bar-red-or-one-true-lane-other-warp`). Wrong reading
separated: a reduction over the arriving warp alone (thread 0 gets 0). -/
theorem or_other_warp : summary orOther = some ([], true) := by native_decide

def orNeverFalse : String :=
  "name bar.red.or.pred over two warps: thread 0's result is never false while thread 32's predicate is true\nrecords PTX S:26724-26732\nstatus PTX (S:26724-26727: the c predicates are combined using the reduction operator and the final value is written to every waiting thread; S:26730-26732: .or indicates if any of the threads had a True predicate)\nnote Twin of bar-red-or-one-true-lane-other-warp, the same program with the outcome PTX forbids. A reduction over the arriving warp alone admits it.\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 32;\n  bar.red.or.pred %p1, 0, %p0;\n  selp.u32 %r1, 1, 0, %p1;\n  @!%p0 st.global.u32 [out], %r1;\nthread 0 32\n  bra W;\nfinal out = 0\n"

/-- The same program: thread 0's 0 is not admitted (`bar-red-or-other-warp-true-never-false`). Wrong reading separated:
a waiter reading any phase's result, or none (0 admitted). -/
theorem or_never_false : summary orNeverFalse = some ([], false) := by native_decide

def popcLanes : String :=
  "name bar.red.popc.u32 counts the executing threads, not 32 per warp: lanes 0 and 1 of warp 0 and lane 32 of warp 1, all true, give 3\nrecords T894; hardware/index/collectives.md:5\nstatus HW+ · B A H (T894: barrier.red aggregates the executing lanes' predicates, not 32 per warp, popc over 33 threads being 33; 0 wrong answers at 33-80 threads)\nnote T894's finding on a three-thread launch: warp 0 holds lanes 0 and 1 and warp 1 lane 32 (block 33, unlisted places run no thread), every predicate true. The uncounted phase counts the CTA's two warps (64 threads), while the reduction combines the three executing threads' predicates (S:26729-26731). Thread 0 stores its result. A reduction weighted by each arrival's share of its warp's count gives 64.\nexpect allowed\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.lt.u32 %p0, %r0, 64;\n  bar.red.popc.u32 %r1, 0, %p0;\n  setp.eq.u32 %p1, %r0, 0;\n  @%p1 st.global.u32 [out], %r1;\nthread 0 1\n  bra W;\nthread 0 32\n  bra W;\nfinal out = 3\n"

/-- Lanes 0 and 1 of warp 0 and lane 32 of warp 1, all true, at an uncounted `bar.red.popc.u32`: the phase counts 64
(`Env.barCount`, `weight`), and the reduction `.add 32` counts the three predicates, 3 admitted (T894). Wrong reading
separated: a predicate weighted by its arrival's share of the warp (64). -/
theorem popc_lanes : summary popcLanes = some ([], true) := by native_decide

def popcNotWeights : String :=
  "name bar.red.popc.u32 over lanes 0 and 1 of warp 0 and lane 32 of warp 1, all true, never gives 64\nrecords PTX S:26729-26731; context: T894 (hardware/index/collectives.md:5)\nstatus PTX (S:26730-26731: the result of .popc is the number of threads with a True predicate); context: T894, popc over 33 threads being 33 (B A H)\nnote Twin of bar-red-popc-counts-launched-lanes with the outcome a weighted reading gives: the phase counts 64 threads (two warps, S:26693-26694), but three threads execute the instruction.\nexpect forbidden\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.lt.u32 %p0, %r0, 64;\n  bar.red.popc.u32 %r1, 0, %p0;\n  setp.eq.u32 %p1, %r0, 0;\n  @%p1 st.global.u32 [out], %r1;\nthread 0 1\n  bra W;\nthread 0 32\n  bra W;\nfinal out = 64\n"

/-- The same program: 64 is not admitted. -/
theorem popc_not_weights : summary popcNotWeights = some ([], false) := by native_decide

def popcNeg : String :=
  "name bar.red.popc.u32 of !c: c true at thread 0 alone, so the complement is true at threads 1 and 32, giving 2\nrecords PTX S:26677-26681, S:26724-26731\nstatus PTX (S:26724-26725: \"The c predicate (or its complement) from all threads ... are combined\"; S:26730-26731: .popc is the number of threads with a True predicate); no record runs a complemented predicate\nnote Three threads: lanes 0 and 1 of warp 0, lane 32 of warp 1 (block 33). Thread 0 stores its result.\nexpect unseen\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 0;\n  bar.red.popc.u32 %r1, 0, !%p0;\n  @%p0 st.global.u32 [out], %r1;\nthread 0 1\n  bra W;\nthread 0 32\n  bra W;\nfinal out = 2\n"

/-- `!c` with `c` true at thread 0 alone: the complement is true at threads 1 and 32, 2 admitted (S:26724–26725).
Wrong reading separated: `!` dropped (1). -/
theorem popc_negated : summary popcNeg = some ([], true) := by native_decide

def popcNegNotPlain : String :=
  "name bar.red.popc.u32 of !c never counts c: c true at thread 0 alone, so the result is never 1\nrecords PTX S:26677-26681, S:26724-26731\nstatus PTX (S:26724-26725: \"The c predicate (or its complement)\"; S:26730-26731: .popc is the number of threads with a True predicate)\nnote Twin of bar-red-popc-negated-predicate with the outcome of a reading that drops the complement.\nexpect forbidden\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 0;\n  bar.red.popc.u32 %r1, 0, !%p0;\n  @%p0 st.global.u32 [out], %r1;\nthread 0 1\n  bra W;\nthread 0 32\n  bra W;\nfinal out = 1\n"

/-- The same program: 1, the plain predicate's count, is not admitted. -/
theorem popc_negated_not_plain : summary popcNegNotPlain = some ([], false) := by native_decide

def besideSync : String :=
  "name bar.red beside bar.sync on barrier 1, count 64, in one phase: unpredictable\nrecords PTX S:26739-26740, S:26749-26750\nstatus PTX (S:26749-26750: \"barrier{.cta}.red should not be intermixed with barrier{.cta}.sync or barrier{.cta}.arrive using the same active barrier. Execution in this case is unpredictable.\")\nnote One listed lane per warp; both name barrier 1 and count 64, the CTA's two warps, so the two arrivals share one phase.\nexpect bad\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 0;\n  bar.red.or.pred %p1, 1, 64, %p0;\n  st.global.u32 [out], 1;\nthread 0 32\n  bar.sync 1, 64;\nfinal out = 1\n"

/-- `bar.red.or.pred` and `bar.sync` on barrier 1 at count 64 in one phase name two forms (`BarState.form`): the later
arrival gives no state, and the wait is never answered: bad [hang] (S:26749–26750). Wrong reading separated: `.red`
mixing with `.sync` as `.arrive` does (clean). -/
theorem red_beside_sync : summary besideSync = some (["hang"], false) := by native_decide

def besideArrive : String :=
  "name bar.red beside bar.arrive on barrier 1, count 64, in one phase: unpredictable\nrecords PTX S:26749-26750\nexpect bad\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 0;\n  bar.red.or.pred %p1, 1, 64, %p0;\n  st.global.u32 [out], 1;\nthread 0 32\n  bar.arrive 1, 64;\nfinal out = 1\n"

/-- `bar.red.or.pred` beside `bar.arrive` on barrier 1 at count 64 in one phase: bad [hang], as beside `.sync`. Wrong
reading separated: `.red` mixing with `.arrive` as `.sync` does (clean). -/
theorem red_beside_arrive : summary besideArrive = some (["hang"], false) := by native_decide

def orBesideAnd : String :=
  "name bar.red.or.pred beside bar.red.and.pred on barrier 1, count 64, in one phase\nrecords PTX S:26724-26725, S:26739-26740\nstatus PTX (S:26739-26740: different warps may execute different forms using the same barrier name and thread count; S:26724-26725: the predicates are combined \"using the specified reduction operator\", one, and PTX gives no result for two); no record runs two operators in one phase (T896 and T900 run each in a phase of its own)\nnote One listed lane per warp, both predicates true, so .or and .and agree on 1. The model calls the phase undefined (D-REDOP, Model/Event.lean, BarState.arrive).\nexpect unseen\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  mov.u32 %r0, %tid.x;\n  setp.lt.u32 %p0, %r0, 64;\n  bar.red.or.pred %p1, 1, 64, %p0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nthread 0 32\n  mov.u32 %r0, %tid.x;\n  setp.lt.u32 %p0, %r0, 64;\n  bar.red.and.pred %p1, 1, 64, %p0;\nfinal out = 1\n"

/-- `.or` beside `.and` in one phase, both predicates true: the operation is part of the phase's form, so the later
arrival gives no state: bad [hang] (D-REDOP). Wrong reading separated: each waiter applying its own operation (clean,
1 admitted). -/
theorem or_beside_and : summary orBesideAnd = some (["hang"], false) := by native_decide

def thenSync : String :=
  "name bar.red.or.pred then bar.sync on barrier 0 in the next phase, as fi-moe-finalize-small-batch does, then a publish through the bar.sync\nrecords T896; hardware/index/collectives.md:5; PTX S:26709-26710, S:26749-26750, S:7273-7274\nstatus HW+ · B A H (T896: a popc phase of barrier.red, then a sync phase, then AND and OR phases on barrier 1, every answer right in every CTA)\nnote The shape of fi-moe-finalize-small-batch (fi-moe-finalize-small-batch.ptx:516): bar.red.or.pred on barrier 0 with no count, a branch on its result, uniform since every thread receives the one reduction, then bar.sync 0. The barrier completes and is reinitialized between the two (S:26709-26710), so they are not intermixed in one active barrier (S:26749-26750). Thread 32 stores x before the bar.sync and thread 0 loads it after (S:7273-7274). A reading that never lets bar.red and bar.sync share a barrier calls the program bad.\nexpect allowed\nprogram clean\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 32;\n  bar.red.or.pred %p1, 0, %p0;\n  not.pred %p2, %p1;\n  @%p2 bra END;\n  @%p0 st.global.u32 [x], 9;\n  bar.sync 0;\n  @!%p0 ld.global.u32 %r1, [x];\n  @!%p0 st.global.u32 [out], %r1;\n  END:\nthread 0 32\n  bra W;\nfinal out = 9\n"

/-- The production kernel's shape: `bar.red.or.pred` on barrier 0, a branch on its result, then `bar.sync 0`, a store
before it and a load after: the red phase completes before the sync phase starts, its form reset (`BarState.arrive`),
so the two do not conflict: clean, 9 admitted (T896). Wrong reading separated: `.red` never sharing a barrier with
`.sync` (bad). -/
theorem red_then_sync : summary thenSync = some ([], true) := by native_decide

def publishes : String :=
  "name A store before bar.red is seen by another warp's load after its bar.red: the stale value is forbidden\nrecords PTX S:7273-7274, S:26712-26716\nstatus PTX (S:7273-7274: a bar{.cta}.red operation synchronizes with a bar{.cta}.red operation executed on the same barrier; S:26712-26716: prior memory accesses are performed relative to all participating threads when the barrier completes)\nnote One listed lane per warp, uncounted bar.red.popc on barrier 0. Thread 32 stores x before it, thread 0 loads x after it. A reading in which bar.red orders no memory calls the program racy and admits the stale value.\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.eq.u32 %p0, %r0, 32;\n  @%p0 st.global.u32 [x], 9;\n  bar.red.popc.u32 %r2, 0, %p0;\n  @!%p0 ld.global.u32 %r1, [x];\n  @!%p0 st.global.u32 [out], %r1;\nthread 0 32\n  bra W;\nfinal out = 0\n"

/-- A store before `bar.red`, a load in the other warp after it: the arrival releases and the wait acquires, as for
`.sync` (`barEvs`, S:7273–7274): clean, the stale 0 not admitted. Wrong reading separated: `bar.red` ordering no memory
(bad [race], 0 admitted). -/
theorem red_publishes : summary publishes = some ([], false) := by native_decide

def ownPhase : String :=
  "name Four warps at bar.red.popc.u32 on barrier 1, count 64: each waiter receives its own phase's result, so thread 0, whose predicate is true, never receives 0\nrecords PTX S:26693-26700, S:26709-26710, S:26724-26731\nstatus PTX (S:26725-26727: \"Once the barrier count is reached, the final value is written to the destination register in all threads waiting at the barrier\"; S:26709-26710: the barrier is then reinitialized); no record runs more warps than the count at barrier.red\nnote One listed lane per warp (block 97). Predicates are true in warps 0 and 1 and false in warps 2 and 3. Each phase takes two warps, so thread 0 receives 2 (paired with warp 1) or 1 (paired with warp 2 or 3). A reading in which a waiter receives the latest completed phase's result admits 0, where warps 2 and 3 complete the second phase before thread 0's wait returns.\nexpect forbidden\nblock 97\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  setp.lt.u32 %p0, %r0, 64;\n  bar.red.popc.u32 %r1, 1, 64, %p0;\n  setp.eq.u32 %p1, %r0, 0;\n  @%p1 st.global.u32 [out], %r1;\nthread 0 32\n  bra W;\nthread 0 64\n  bra W;\nthread 0 96\n  bra W;\nfinal out = 0\n"

/-- Four warps at `bar.red.popc.u32` on barrier 1 at count 64, true in warps 0 and 1: each phase's result is kept
(`BarState.done`) and each wait reads its own phase's, whichever later state it reads (`Val.result`), so thread 0 gets
2 or 1, never 0. Wrong reading separated: a wait reading the latest completed phase's result (0 admitted where warps 2
and 3 complete the second phase first). -/
theorem red_own_phase : summary ownPhase = some ([], false) := by native_decide

def zeroCount : String :=
  "name bar.red.popc.u32 with a count of 0 in a register: the omitted count, the CTA's two warps, completes and gives 2\nrecords T894; PTX S:26693-26696\nexpect allowed\nprogram clean\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  W:\n  mov.u32 %r0, %tid.x;\n  mov.u32 %r5, 0;\n  setp.lt.u32 %p0, %r0, 64;\n  barrier.red.popc.u32 %r1, 1, %r5, %p0;\n  setp.eq.u32 %p1, %r0, 0;\n  @%p1 st.global.u32 [out], %r1;\nthread 0 32\n  bra W;\nfinal out = 2\n"

/-- A count of 0 in a register at `barrier.red`: the omitted count, the CTA's two warps (`Env.barCount` with a waiting
form; T894), so the phase completes and gives 2: clean. Wrong reading separated: 0 invalid at `.red` as at `.arrive`
(bad [undefined]). -/
theorem red_zero_count : summary zeroCount = some ([], true) := by native_decide

#print axioms or_other_warp
#print axioms or_never_false
#print axioms popc_lanes
#print axioms popc_not_weights
#print axioms popc_negated
#print axioms popc_negated_not_plain
#print axioms red_beside_sync
#print axioms red_beside_arrive
#print axioms or_beside_and
#print axioms red_then_sync
#print axioms red_publishes
#print axioms red_own_phase
#print axioms red_zero_count

end Lachesis.BarRed
