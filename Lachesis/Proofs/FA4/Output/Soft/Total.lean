import Proofs.FA4.Output.Soft.Sum

/-!
# Agreement of the two P32 consumers

Recover the conversion source registers, show they stay unchanged through
the two possible election branches, and instantiate the packed reduction.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Flow.Origin (Refines Gives result)
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)
open Lachesis.FA4.Matrix (Block)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {x : ThreadTape d runs t}
  {i w k lo hi m a n old prev : Nat} {inspect : Cut.Inspection} {rows : List Cut.Row}
  {cs : List Line} {P : Nat → Nat} {p : Bool}

private theorem Window.probabilities (hw : Window b f x w) (v : Visit b f x i)
    (hp : Cut.Page inspect f x rows) (hs : Sum.saved d (b.z == 0) k)
    (hc : Consumed x i (code d (b.z == 0)) k lo hi) :
    Refines x w (Sum.onTape (code d (b.z == 0)) k) {cat 32 hi lo} := by
  obtain ⟨as,r,y,hcs,hargs,_⟩ := hc
  simp only [Sum.saved,Bool.and_eq_true,decide_eq_true_eq,hcs,Option.any_some,beq_iff_eq] at hs
  obtain ⟨⟨hk,rfl⟩,hu⟩ := hs
  have hr := hw.keeps v hp hk (Nat.zero_le _) hu
  let z := Sum.registers (code d (b.z == 0)) k
  have ha := (Front.mapM_getElem? hargs).2
  exact .pack (.reg ((hr z.1 (by simp [z])).trans (ha 1)))
    (.reg ((hr z.2 (by simp [z])).trans (ha 0))) _

private theorem Sum.refines (h : ∀ k < 64, Refines x w (onTape cs k) {cat 32 (P (2*k+1)) (P (2*k))})
    (hr : p = false → (x.st w).regs 2456 = some prev ∧ (x.st w).regs 2853 = some a) :
    let base := initial AluOp.image {prev} {a} {0}
    let pairs := fun k => ({cat 32 (P (2*k+1)) (P (2*k))} : Set Nat)
    Refines x w (.alu (packed .add) (inputs Origin.alu p seed (onTape cs)))
      ((packed .add).image (inputs AluOp.image p base pairs)) := by
  intro base pairs
  have hs (hp : p = false) : Refines x w seed base :=
    .alu _ (.cons (.alu _ (.cons (.reg (hr hp).1) (.cons (.reg (hr hp).2) .nil)))
      (.cons (.mov (.imm 0)) .nil))
  have hc (u) (hu : u < 4) (j) (hj : j ≤ 15) :
      Refines x w (chain Origin.alu p seed (onTape cs) u j) (chain AluOp.image p base pairs u j) := by
    induction j with
    | zero =>
      rw [chain,chain]
      split
      · rename_i hp
        simp only [Bool.and_eq_true] at hp
        exact .alu _ (.cons (hs (by simpa using hp.1)) (.cons (h _ (by omega)) .nil))
      · exact h u (by omega)
    | succ j ih =>
      rw [chain,chain]
      exact .alu _ (.cons (ih (by omega)) (.cons (h _ (by omega)) .nil))
  have he (u) (hu : u < 4) := hc u hu 15 le_rfl
  exact .alu _ (.cons (.alu _ (.cons (he 0 (by decide)) (.cons (he 1 (by decide)) .nil)))
    (.cons (.alu _ (.cons (he 2 (by decide)) (.cons (he 3 (by decide)) .nil))) .nil))

theorem Window.total (hw : Window b f x w) (v : Visit b f x i) (hp : Cut.Page inspect f x rows)
    (hd : decodeKernelText text = .ok d) (hr : Register x i (code d (b.z == 0)) (b.z == 0) old m a n)
    (ho : b.z = 0 → old = 0xff800000)
    (hc : ∀ k < 64, Consumed x i (code d (b.z == 0)) k (P (2*k)) (P (2*k+1))) :
    ∃ prev sum, Entry b x i old prev ∧ RowSum (b.z == 0) prev a P sum ∧ Exit b f x w m a sum := by
  have hg := Sum.valid hd (b.z == 0)
  simp only [Sum.checked,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨hkeep,hmax⟩,hprev⟩,hz⟩,hfinal⟩,hdst⟩ := hg
  have hmax' := hw.keeps v hp (k := Graph.current (b.z == 0)+1) (by cases (b.z == 0) <;> decide)
    le_rfl hmax 1588 (by simp)
  have hs : ∃ prev, Entry b x i old prev ∧
      ((b.z == 0) = false → (x.st w).regs 2456 = some prev ∧ (x.st w).regs 2853 = some a) ∧
      (b.z ≠ 0 → (x.st (w+length (b.z == 0))).regs 2853 = some a) := by
    by_cases he : b.z = 0
    · exact ⟨0,by simp [Entry,he,ho he],by simp [he],by simp [he]⟩
    have hfalse : (b.z == 0) = false := by simp [he]
    obtain ⟨⟨⟨hu,hf⟩,hf'⟩,hmul⟩ := hprev.resolve_left he
    obtain ⟨_,_,hm⟩ := hw.path.result hmul
    obtain ⟨prev,_,hl,_⟩ := hm.binary
    have hl' : (x.st w).regs 2456 = some prev := Origin.gives_source.mp hl
    have hbefore := hw.keeps v hp (Nat.zero_le _) (Nat.zero_le _) hu 2456 (by simp)
    have hb : Graph.factor+1 ≤ width (b.z == 0) := by rw [hfalse]; decide
    have hfirst := hw.keeps v hp hb (Nat.zero_le _) hf 2853 (by simp)
    have hlast := hw.keeps v hp hb le_rfl hf' 2853 (by simp)
    refine ⟨prev,?_,fun _ => ⟨hl',hfirst.trans (hr.mul hfalse)⟩,fun _ => hlast.trans (hr.mul hfalse)⟩
    rw [Entry,ite_eq_right he]
    exact ⟨hr.prev hfalse,hbefore.symm.trans hl'⟩
  obtain ⟨prev,hentry,hseed,hend⟩ := hs
  obtain ⟨z,hz',hpacked⟩ := hw.path.result hz
  obtain ⟨sum,hs',hadd⟩ := hw.path.result hfinal
  have hsum := (hs' sum).mpr rfl
  rw [hdst,Origin.gives_source] at hsum
  refine ⟨prev,sum,hentry,⟨z,?_,?_⟩,hw,hmax'.trans hr.max,hend,hsum⟩
  · exact Sum.refines (fun k hk => hw.probabilities v hp (hkeep k hk) (hc k hk)) hseed hpacked
  · have he : Refines x w (result (reduction d (b.z == 0)) (Sum.packedAt (b.z == 0))) {z} :=
      fun _ h => (hz' _).mp h
    obtain ⟨l,h,hl,hh,ho⟩ := hadd.binary
    have hl' : l = element z 0 := he.part 0 32 hl
    have hh' : h = element z 1 := he.part 32 32 hh
    rwa [hl',hh'] at ho

end Lachesis.FA4.Out.Softmax
