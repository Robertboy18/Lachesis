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

  {start span wait len : Nat} {spec : Layout} {red : List Line} {op : Conversions}

def Preserved (x : ThreadTape d runs t) (i w start span wait len : Nat) : Prop :=
  ∀ {k m : Nat} {ds : List Nat}, k ≤ span → m ≤ len →
    Tape.untouched d.body (start+k) (wait+m) ds →
    ∀ r ∈ ds, (x.st (w+m)).regs r = (x.st (i+k)).regs r

private theorem Preserved.probabilities (keep : Preserved x i w start span wait len)
    (hs : Sum.saved d op cs start span wait k)
    (hc : Consumed op x i cs k lo hi) :
    Refines x w (Sum.onTape op cs k) {cat 32 hi lo} := by
  obtain ⟨as,r,y,hcs,hargs,_⟩ := hc
  simp only [Sum.saved,Bool.and_eq_true,decide_eq_true_eq,hcs,Option.any_some,beq_iff_eq] at hs
  obtain ⟨⟨hk,rfl⟩,hu⟩ := hs
  have hr := keep hk (Nat.zero_le _) hu
  let z := Sum.registers op cs k
  have ha := (Front.mapM_getElem? hargs).2
  exact .pack (.reg ((hr z.1 (by simp [z])).trans (ha 1)))
    (.reg ((hr z.2 (by simp [z])).trans (ha 0))) _

private theorem Sum.refines (h : ∀ k < 64, Refines x w (onTape spec.conversion cs k) {cat 32 (P (2*k+1)) (P (2*k))})
    (hr : p = false → (x.st w).regs spec.prev = some prev ∧ (x.st w).regs spec.factor = some a) :
    let base := initial AluOp.image {prev} {a} {0}
    let pairs := fun k => ({cat 32 (P (2*k+1)) (P (2*k))} : Set Nat)
    Refines x w (.alu (packed .add) (inputs Origin.alu p (seed spec) (onTape spec.conversion cs)))
      ((packed .add).image (inputs AluOp.image p base pairs)) := by
  intro base pairs
  have hs (hp : p = false) : Refines x w (seed spec) base :=
    .alu _ (.cons (.alu _ (.cons (.reg (hr hp).1) (.cons (.reg (hr hp).2) .nil)))
      (.cons (.mov (.imm 0)) .nil))
  have hc (u) (hu : u < 4) (j) (hj : j ≤ 15) :
      Refines x w (chain Origin.alu p (seed spec) (onTape spec.conversion cs) u j) (chain AluOp.image p base pairs u j) := by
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

theorem Sum.total (keep : Preserved x i w start span wait len)
    (path : Origin.Segment x w red)
    (hg : Sum.checked d p spec cs red start span wait len)
    (hcurrent : Graph.current spec p+1 ≤ span) (hfactor : Graph.factor spec+1 ≤ span)
    (hr : Register spec x i cs p old m a n)
    (hc : ∀ k < 64, Consumed spec.conversion x i cs k (P (2*k)) (P (2*k+1))) :
    ∃ prev sum, (p = true → prev = 0) ∧ (p = false → (x.st i).regs spec.prev = some prev) ∧
      RowSum p prev a P sum ∧ (x.st (w+len)).regs spec.saved = some m ∧
      (p = false → (x.st (w+len)).regs spec.factor = some a) ∧
      (x.st (w+len)).regs spec.sum = some sum := by
  simp only [Sum.checked,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨hkeep,hmax⟩,hprev⟩,hz⟩,hfinal⟩,hdst⟩ := hg
  have hmax' := keep hcurrent le_rfl hmax spec.saved (by simp)
  have hs : ∃ prev, (p = true → prev = 0) ∧ (p = false → (x.st i).regs spec.prev = some prev) ∧
      (p = false → (x.st w).regs spec.prev = some prev ∧ (x.st w).regs spec.factor = some a) ∧
      (p = false → (x.st (w+len)).regs spec.factor = some a) := by
    by_cases he : p = true
    · exact ⟨0,by simp [he]⟩
    have hfalse : p = false := by simpa using he
    obtain ⟨⟨⟨hu,hf⟩,hf'⟩,hmul⟩ := hprev.resolve_left he
    obtain ⟨_,_,hm⟩ := path.result hmul
    obtain ⟨prev,_,hl,_⟩ := hm.binary
    have hl' : (x.st w).regs spec.prev = some prev := Origin.gives_source.mp hl
    have hbefore := keep (Nat.zero_le _) (Nat.zero_le _) hu spec.prev (by simp)
    have hfirst := keep hfactor (Nat.zero_le _) hf spec.factor (by simp)
    have hlast := keep hfactor le_rfl hf' spec.factor (by simp)
    exact ⟨prev,fun e => (he e).elim,fun _ => hbefore.symm.trans hl',
      fun _ => ⟨hl',hfirst.trans (hr.mul hfalse)⟩,fun _ => hlast.trans (hr.mul hfalse)⟩
  obtain ⟨prev,hentry,hread,hseed,hend⟩ := hs
  obtain ⟨z,hz',hpacked⟩ := path.result hz
  obtain ⟨sum,hs',hadd⟩ := path.result hfinal
  have hsum := (hs' sum).mpr rfl
  rw [hdst,Origin.gives_source] at hsum
  refine ⟨prev,sum,hentry,hread,⟨z,?_,?_⟩,hmax'.trans hr.max,hend,hsum⟩
  · exact Sum.refines (spec:=spec) (fun k hk => keep.probabilities (hkeep k hk) (hc k hk)) hseed hpacked
  · have he : Refines x w (result red (len-3)) {z} := fun _ h => (hz' _).mp h
    obtain ⟨l,h,hl,hh,ho⟩ := hadd.binary
    have hl' : l = element z 0 := he.part 0 32 hl
    have hh' : h = element z 1 := he.part 32 32 hh
    rwa [hl',hh'] at ho

theorem Window.total (hw : Window b f x w) (v : Visit b f x i) (hp : Cut.Page inspect f x rows)
    (hd : decodeKernelText text = .ok d)
    (hr : Register (layout (b.z == 0)) x i (code d (b.z == 0)) (b.z == 0) old m a n)
    (ho : b.z = 0 → old = 0xff800000)
    (hc : ∀ k < 64, Consumed casts x i (code d (b.z == 0)) k (P (2*k)) (P (2*k+1))) :
    ∃ prev sum, Entry b x i old prev ∧ RowSum (b.z == 0) prev a P sum ∧ Exit b f x w m a sum := by
  let p := b.z == 0
  have keep : Preserved x i w (first p) (width p) (waitPC p) (length p) :=
    preserve (f:=f) (tile:=b.tile+1) (z:=b.z) (fun hj => location hp hj)
      v.before v.atPos hw.live hw.pos hw.pc (by cases (b.z == 0) <;> decide)
  obtain ⟨prev,sum,hz,hs,hrow,hmax,hfac,ht⟩ := Sum.total (P:=P) keep hw.path (Sum.valid hd p)
    (by cases p <;> decide) (by cases p <;> decide) hr hc
  refine ⟨prev,sum,?_,hrow,hw,hmax,fun h => hfac (by simp [p,h]),ht⟩
  unfold Entry
  split
  next h => exact ⟨ho h,hz (by simp [p,h])⟩
  next h => exact ⟨hr.prev (by simp [h]),hs (by simp [p,h])⟩

end Lachesis.FA4.Out.Softmax
