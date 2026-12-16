import Proofs.FA4Clc.Paths.Profile
import Proofs.Kit.Matrix.Port

/-!
# Recovering observations at a data site

For an obligatory site the trace supplies both its location and its
operands. For an optional instruction, the preceding observation still
identifies the current tile and key.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow Flow.Barriers Flow.Barriers.Walk Mailbox
open FA4 (Profile Thread)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}
  {f : Profile ℓ runs} {p : FA4.Point} {n : Nat}
  {w : Work ℓ} {i : Instr Nat} {g : Guard Nat}

namespace ProfileOf

variable (H : ProfileOf tape win v f)
include H

theorem pc (_hit : n < (runs t).length) : (f.pos t n).pc = ((tape t).st n).pc := by
  rw [H.pos]
  rfl

theorem prior (mem : listed (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) p) :
    f.Prior d t p :=
  (H.read t).prior (H.prefer t) (H.pos t) (Listed.slot mem)

theorem entered (hit : n < (runs t).length) (mark : recorder.keep (f.pos t n).pc) :
    listed (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) (f.pos t n) := by
  rw [H.pc hit] at mark
  rw [H.pos]
  obtain ⟨vs,hv⟩ := (H.read t).present hit mark
  exact (contains.mp hv).1

theorem used (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1))
    (hit : n < (runs t).length)
    (line : d.body[((tape t).st n).pc]? = some (g,i)) (active : Routing.directions i ≠ []) :
    Routing.marked (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) (f.pos t n) := by
  have lt : t.2.val < 512 := by simpa [KLaunch.nthreads,block,PTX.vol] using t.2.isLt
  rw [← H.pc hit] at line
  exact sync hd lt line active (H.entered hit (keep hd line active))

theorem localize (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home) :
    Readout recorder (tape t) (book w t.2 (f.wins t)) ∧
      f.pos t = place recorder (tape t) (book w t.2 (f.wins t)) := by
  have eq : w = Work.ofStream (ℓ := ℓ) t.1 (v t.1) := by rw [atC]; exact home
  rw [eq]
  exact ⟨H.read t,H.pos t⟩

theorem earlier (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)
    (mem : listed w t.2 (f.wins t) p) : f.Prior d t p := by
  obtain ⟨read,pos⟩ := H.localize home atC
  exact read.prior (H.prefer t) pos (Listed.slot mem)

private theorem observed (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)
    (hit : n < (runs t).length) (hp : f.pos t n = p) (mem : listed w t.2 (f.wins t) p)
    (line : d.body[p.pc]? = some (g,i)) :
    (if g.eval ((ℓ.prog d).env t) ((tape t).st n) = some true then
      (registers p.pc ++ args i).mapM (((tape t).st n).val ((ℓ.prog d).env t)) else none) =
      actual w t.2 (f.wins t) p := by
  obtain ⟨read,pos⟩ := H.localize home atC
  have actual := read.values hit (Listed.slot mem) ((congrFun pos n).symm.trans hp)
  have eq := (H.pc hit).symm.trans (congrArg FA4.Point.pc hp)
  have yes : recorder.keep p.pc := read.marked _ (Listed.slot mem)
  change ((ℓ.prog d).env t).code[p.pc]? = some (g,i) at line
  simp only [Recorder.sample,eq,yes,ite_true,line,Option.bind_some,Slot.tag,
    Option.some.injEq,Record.mk.injEq,true_and] at actual
  exact actual

omit H in
private theorem split_read {as bs : List (Src Nat)} {ys zs : List Nat} {v : Src Nat → Option Nat}
    (hlen : as.length = ys.length)
    (h : (as ++ bs).mapM v = some (ys ++ zs)) :
    as.mapM v = some ys ∧ bs.mapM v = some zs := by
  induction as generalizing ys with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨rfl,h⟩
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨x,h⟩ := mapM_head.mp h
      obtain ⟨f,g⟩ := ih (by simpa using hlen) h
      exact ⟨mapM_head.mpr ⟨x,f⟩,g⟩

omit H in
private theorem unguarded {t : Nat} {won : Bool} (h : values w t won p = none) :
    registers p.pc = [] := by
  have off {pc k : Nat} {first : Bool} (h : data t won first k pc = none) :
      registers pc = [] := by
    unfold data at h
    have hrs : ((400 ≤ pc && pc < 700) || 1400 ≤ pc) = false := by
      split at h
      · rename_i range
        simp only [Bool.and_eq_true,decide_eq_true_eq] at range
        simp; omega
      split at h
      · rename_i opt
        simp at opt
        rcases opt.1 with rfl|rfl|rfl|rfl <;> decide
      split at h <;> contradiction
    simp [registers,observe,hrs]
  obtain ⟨_|j,z,pc⟩ := p <;> exact off h

theorem seen (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)
    (hit : n < (runs t).length) (hp : f.pos t n = p) (mem : listed w t.2 (f.wins t) p)
    (line : d.body[p.pc]? = some (g,i)) :
    (if g.eval ((ℓ.prog d).env t) ((tape t).st n) = some true then
      (args i).mapM (((tape t).st n).val ((ℓ.prog d).env t)) else none) =
      values w t.2 (f.wins t) p := by
  have h := H.observed home atC hit hp mem line
  unfold actual at h
  cases hx : values w t.2 (f.wins t) p with
  | none => simpa only [hx,Option.map_none,unguarded hx,List.nil_append] using h
  | some vs =>
    rw [hx,Option.map_some] at h
    split at h
    · rename_i hg
      rw [ite_eq_left hg]
      exact (split_read (by simp [registers,readings,terms]) h).2
    contradiction

/-- Additional live registers of the very traversal that supplied the
memory and synchronization operands. -/
theorem details (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)
    (hit : n < (runs t).length) (hp : f.pos t n = p) (mem : listed w t.2 (f.wins t) p)
    (line : d.body[p.pc]? = some (g,i))
    (active : (values w t.2 (f.wins t) p).isSome) :
    (registers p.pc).mapM (((tape t).st n).val ((ℓ.prog d).env t)) =
      some (readings w t.2 p) := by
  have h := H.observed home atC hit hp mem line
  obtain ⟨vs,hv⟩ := Option.isSome_iff_exists.mp active
  rw [actual,hv,Option.map_some] at h
  split at h
  · exact (split_read (by simp [registers,readings,terms]) h).1
  contradiction

theorem anchor (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)
    (hit : n < (runs t).length) {lo : Nat} (mark : recorder.keep lo)
    (le : lo ≤ (f.pos t n).pc) :
    ∃ k, lo ≤ k ∧ k ≤ (f.pos t n).pc ∧
      listed w t.2 (f.wins t) { f.pos t n with pc := k } := by
  obtain ⟨read,pos⟩ := H.localize home atC
  rw [pos] at le ⊢
  induction n with
  | zero =>
    obtain ⟨v,hv⟩ := read.present hit read.start
    exact ⟨_,le,le_rfl,(contains.mp hv).1⟩
  | succ n ih =>
    cases active : recorder.keep ((tape t).st (n+1)).pc with
    | true =>
      obtain ⟨v,hv⟩ := read.present hit active
      exact ⟨_,le,le_rfl,(contains.mp hv).1⟩
    | false =>
      have earlier : lo ≤ ((tape t).st n).pc := le_of_not_gt fun bad =>
        Nat.not_lt_of_ge le ((read.jump hit active).2 lo bad mark)
      obtain ⟨k,hk,gt,mem⟩ := ih (by omega) earlier
      obtain ⟨eq,lt⟩ := read.adjacent hit active
      refine ⟨k,hk,gt.trans lt.le,?_⟩
      rw [eq]
      exact mem

end ProfileOf
end Lachesis.FA4Clc.Proof.Paths
