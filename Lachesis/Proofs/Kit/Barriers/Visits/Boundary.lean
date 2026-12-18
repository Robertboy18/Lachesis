import Proofs.Kit.Barriers.Visits.Stream
import Proofs.Kit.Warp.Later

/-!
# Meetings before a mailbox acquire

A lane can be poised at a meeting omitted from the ordinary run. A
peer that has acquired the next response must already have taken that
meeting. Compare convergent visits only up to and including the two
instructions in question, before using either instruction's result.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Front Walk

theorem noMask (guard : Guard Nat) (z : Instr Nat) (test : replyLoad (guard,z)) :
    z.mask = none := by
  unfold replyLoad at test
  split at test
  · rename_i h
    cases h
    rfl
  contradiction

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  {w : Nat} {C : Warp.Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j m : Nat}
  {r : StepOut Loc} {y : State} {l : Loc} {o : Offer} {ins : Offers}

theorem observations_mono (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs) (w : Nat) t :
    Monotone (observations tape input w t) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold observations
  rw [acquires_succ]
  exact Nat.le_add_right _ _

private theorem joint_pc {count} (both : Warp.Joint C tape count t u i j)
    (cv : C.cv ((tape t).st i).pc) (cv' : C.cv ((tape u).st j).pc)
    (inside : ((tape t).st i).pc < d.body.length) :
    ((tape t).st i).pc = ((tape u).st j).pc := by
  obtain ⟨_,left,right⟩ := both.regs.2.2
  exact (Warp.pc_of_head left cv inside).trans (Warp.pc_of_head right cv' (both.inside.mp inside)).symm

variable (hr : (ℓ.prog d).Runs runs)
  (ok : Warp.Evidence C replyLoad tape stop (observations tape input w))
  (blk : Warp.Blk ℓ) (check : maskCheck d C)
  (base : ∀ t u, (input t).base = (input u).base)
  (src : ∀ t u, (input t).source = (input u).source)
include hr ok blk check base src

section

variable (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32)
  (hi : i ≤ stop t) (hv : Valid ((ℓ.prog d).env t) ((tape t).st i) r y)
  (meet : Warp.MeetR r l o ins) (low : observations tape input w t i ≤ m)
  (hj : j < (runs u).length) (bound : j ≤ stop u)
  (before : observations tape input w u j ≤ m) (after : m < observations tape input w u (j+1))
include cta warp hi hv meet low hj bound before after

private theorem meeting_before : ∃ k < j, Warp.Visit (runs u) k l := by
  obtain ⟨live,g,z,line,facts⟩ := Warp.stepFacts hv
  obtain ⟨mask,on,word,_⟩ := facts.meet l o ins meet
  have checked : Meetings C d := meetings ok.check noMask
  obtain ⟨cv,guard⟩ := checked line mask
  obtain ⟨other,g',z',line',_⟩ := Warp.stepFacts ((tape u).step (List.getElem?_eq_getElem hj))
  have loops := (Bool.and_eq_true_iff.mp check).2
  have wait : C.cv ((tape u).st j).pc ∧ z'.mask = none := by
    have active : bump ((ℓ.prog d).env u) (input u) (.mb w) ((tape u).st j) ≠ 0 := by
      intro quiet
      unfold observations at after
      rw [acquires_succ,quiet,Nat.add_zero] at after
      exact before.not_gt after
    obtain ⟨_,_,_,_,rfl⟩ := bump.nonzero line' active
    exact ⟨(waitGuards checked loops line' .parity).1,rfl⟩
  have peers := Warp.mates (ℓ := ℓ) (d := d) (t := t) (t' := u) (congrArg Fin.val cta) warp
  have inside := (List.getElem?_eq_some_iff.mp line).1
  rcases Nat.lt_trichotomy (C.visits (tape t) i) (C.visits (tape u) j) with earlier | same | later
  · obtain ⟨k,hk,eq,cv'⟩ := C.prior (tape u) earlier
    have lt := hk.trans hj
    have both := ok.joint hr.2.1 blk cta warp hi (hk.le.trans bound) live ((tape u).fault_free lt) eq.symm
    have pc := joint_pc both cv cv' inside
    have step := step_at (tape u) lt (g := g) (z := z) (by rw [←pc]; exact line)
    obtain ⟨a,b,met⟩ := step.fires ((Warp.guard_eq both.regs.2.1 guard).symm.trans on) mask
    refine ⟨k,hk,_,List.getElem?_eq_getElem lt,a,b,?_⟩
    rw [word,both.regs.1,←peers.meet]
    exact met
  · have both := ok.joint hr.2.1 blk cta warp hi bound live other same
    have pc := joint_pc both cv wait.1 inside
    have eq : z = z' := congrArg Prod.snd (Option.some.inj (line.symm.trans (by rw [pc]; exact line')))
    rw [eq,wait.2] at mask
    contradiction
  obtain ⟨k,hk,eq,cv'⟩ := C.prior (tape t) later
  have lt := hk.trans_le (hi.trans (ok.bound t))
  have both := ok.joint hr.2.1 blk cta warp (hk.le.trans hi) bound ((tape t).fault_free lt) other eq
  have pc := joint_pc both cv' wait.1 (Warp.has_line (tape := tape) lt)
  have hit : ((ℓ.prog d).env t).code[((tape t).st k).pc]? = some (g',z') := by rw [pc]; exact line'
  have test := List.all_eq_true.mp loops _ (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have aligned : observations tape input w t (k+1) = observations tape input w u (j+1) := by
    have age := both.equal
    unfold observations at age ⊢
    rw [acquires_succ,acquires_succ,age,bump.same hit line' test both.regs.2.1 peers.window (base _ _) (src _ _)]
  rw [←aligned] at after
  exact (after.not_ge ((observations_mono tape input w t hk).trans low)).elim

/-- Even if the last meeting faulted, its record counts when comparing
the peer with a later effect. -/
theorem peer_passed :
    ((tape t).st i).meets <
      ((tape u).st (runs u).length).meets + ((tape u).st (runs u).length).fault.toNat := by
  obtain ⟨_,_,_,hit,o',ins',visit⟩ :=
    meeting_before hr ok blk check base src cta warp hi hv meet low hj bound before after
  have word := ((Warp.valid_meets hv).2 l o ins meet).1
  obtain ⟨_,_,lt,eq⟩ := (Warp.later_meets (tape u).last_run.later).2 l o' ins'
    (Warp.meetIn_of_mem (List.mem_of_getElem? hit) visit)
  exact lt_of_eq_of_lt (Loc.meet.inj (word.symm.trans eq)).2.2 lt

end

/-- A meeting at or below the agreed number of acquires has all its
ordinary contributions strictly before the respective stops. -/
theorem peer_before_stop
    (ends : ∀ v, stop v = (runs v).length ∨
      observations tape input w v (stop v) ≤ m ∧ m < observations tape input w v (stop v+1))
    (low : observations tape input w t i ≤ m)
    (left : Warp.Visit (runs t) i l) (right : Warp.Visit (runs u) j l) :
    i < stop t ∧ j < stop u := by
  have hi : i ≤ stop t := by
    rcases ends t with full | ⟨_,high⟩
    · exact (left.length.trans_eq full.symm).le
    exact le_of_not_gt fun late => high.not_ge ((observations_mono tape input w t late).trans low)
  obtain ⟨r,hit,o,ins,meet⟩ := id left
  have hv := (tape t).step hit
  have word := ((Warp.valid_meets hv).2 l o ins meet).1
  rw [Warp.env_meet] at word
  subst l
  have early {v n}
      (visit : Warp.Visit (runs v) n (.meet t.1 (t.2.val/32) ((tape t).st i).meets)) : n < stop v := by
    rcases ends v with full | ⟨before,after⟩
    · exact visit.length.trans_eq full.symm
    by_contra! missing
    obtain ⟨cta,warp⟩ := visit.location hr
    obtain ⟨k,hk,paired⟩ := meeting_before hr ok blk check base src (Fin.ext cta.symm) warp.symm
      hi hv meet low (missing.trans_lt visit.length) le_rfl before after
    obtain ⟨_,lt,eq⟩ := visit.before hr (hk.trans_le missing) paired
    exact lt.ne (Loc.meet.inj eq).2.2.symm
  exact ⟨early left,early right⟩

#print axioms peer_passed
#print axioms peer_before_stop
end Lachesis.Flow.Barriers.Mailbox
