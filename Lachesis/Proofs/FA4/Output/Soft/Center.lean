import Proofs.FA4.Output.Soft.Graph

/-!
# The running maximum and correction factor

The same computed difference controls all three selections. In particular,
the saved maximum and the word used to form the offset may differ when the
maximum is −∞. The actual maximum and factor are retained on the tape.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Flow.Origin (Refines Gives result)
open Lachesis.Front (KDecoded KLaunch Loc)

def select (delta keep replace : Nat) : Nat :=
  AluOp.selp.apply (chooseArgs AluOp.apply id delta keep replace)

def Center (peel : Bool) (scale : Nat) (scores : Nat → Nat) (old m factor offset : Nat) : Prop :=
  ∃ peak ref scaled, Peak peel old scores peak ∧
    (if peel then old = 0xff800000 ∧ m = peak ∧ factor = 0x3f800000 ∧ ref = sanitize AluOp.apply id peak
     else ∃ diff delta a,
       (single .sub).gives [old,sanitize AluOp.apply id peak] diff ∧
       (single .mul).gives [scale,diff] delta ∧ Float.Holds .ex2 true [delta] a ∧
       m = select delta old peak ∧ factor = select delta 0x3f800000 a ∧
       ref = select delta old (sanitize AluOp.apply id peak)) ∧
    (single .mul).gives [scale,ref] scaled ∧ (single .sub).gives [0,scaled] offset

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c} {x : ThreadTape d runs t}
  {i old m n a r : Nat} {S : Nat → Nat} {p : Bool} {cs : List Line} {spec : Layout}

structure Register (spec : Layout) (x : ThreadTape d runs t) (i : Nat) (cs : List Line) (p : Bool)
    (old m factor offset : Nat) : Prop where
  prev : p = false → (x.st i).regs spec.old = some old
  max : (x.st (i+Graph.current spec p+1)).regs spec.saved = some m
  mul : p = false → (x.st (i+Graph.factor spec+1)).regs spec.factor = some factor
  bias : Refines x i (result cs spec.offset) {offset}

private theorem normalized (h : Refines x i (result cs spec.peak) {m}) :
    Refines x i (Graph.normalized spec cs) {sanitize AluOp.apply id m} :=
  .ternary rfl h (.imm _) (.binary rfl h (.imm _))

theorem selected {u v : Origin} (hu : Refines x i u {m}) (hv : Refines x i v {n})
    (hd : Refines x i (result cs (Graph.delta spec)) {a}) :
    Refines x i (.alu .selp (Graph.select spec cs u v)) {select a m n} :=
  .ternary rfl hu hv (.binary rfl hd (.imm _))

private theorem bias (s : Sources spec x i S) (hr : Refines x i (Graph.pivot spec cs p) {r})
    (hg : Gives x i (.alu (single .sub)
      [.alu .mov [imm 0],.alu (single .mul) [reg spec.scale,Graph.pivot spec cs p]]) n) :
    ∃ z, (single .mul).gives [arg ℓ 9 0 4,r] z ∧ (single .sub).gives [0,z] n := by
  obtain ⟨u,z,hu,hz,hn⟩ := hg.binary
  obtain ⟨v,w,hv,hw,hz'⟩ := hz.binary
  have hu' : u = 0 := (Refines.imm 0).mov hu
  have hv' : v = arg ℓ 9 0 4 := Refines.reg s.scale hv
  have hw' : w = r := hr hw
  rw [hu'] at hn
  rw [hv',hw'] at hz'
  exact ⟨z,hz',hn⟩

theorem snapshot {d r n : Nat} (h : result cs r = .source (r+1) (.reg d))
    (hv : ∀ k, Gives x i (result cs r) k ↔ k = n) : (x.st (i+r+1)).regs d = some n := by
  have he := (hv _).mpr rfl
  rw [h,Origin.gives_source,← Nat.add_assoc] at he
  exact he

/-- The repeated segment uses the same rounded delta for its
maximum selection, output rescaling and exponential operand. -/
theorem Sources.delta {cut : Nat → Bool} (s : Sources spec x i S)
    (path : Origin.Segment x i cs) (hp' : Refines x i (result cs spec.peak) {m})
    (hd : Origin.computes cs (Origin.tables cut cs) (Graph.delta spec) (single .mul)
      [reg spec.scale,.alu (single .sub) [reg spec.old,Graph.normalized spec cs]]) :
    ∃ old diff delta, (x.st i).regs spec.old = some old ∧
      (single .sub).gives [old,sanitize AluOp.apply id m] diff ∧
      (single .mul).gives [arg ℓ 9 0 4,diff] delta ∧
      Refines x i (result cs (Graph.delta spec)) {delta} := by
  obtain ⟨delta,hdelta,hd'⟩ := path.result hd
  obtain ⟨u,diff,hu,hdiff,hprod⟩ := hd'.binary
  obtain ⟨old,r,hprev,hr,hminus⟩ := hdiff.binary
  have hu' : u = arg ℓ 9 0 4 := Refines.reg s.scale hu
  have hr' : r = sanitize AluOp.apply id m := normalized (spec:=spec) hp' hr
  rw [hu'] at hprod
  rw [hr'] at hminus
  exact ⟨old,diff,delta,Origin.gives_source.mp hprev,hminus,hprod,fun _ h => (hdelta _).mp h⟩

theorem Sources.center {cut : Nat → Bool} (s : Sources spec x i S)
    (path : Origin.Segment x i cs) (hg : Graph.center spec cs p (Origin.tables cut cs)) :
    ∃ old m a n, Center p (arg ℓ 9 0 4) S old m a n ∧ Register spec x i cs p old m a n := by
  simp only [Graph.center,Bool.and_eq_true,beq_iff_eq] at hg
  obtain ⟨⟨⟨hpeak,hrep⟩,hreg⟩,hbias⟩ := hg
  obtain ⟨peak,hp,hpeak'⟩ := path.result hpeak
  obtain ⟨n,hn,hbias'⟩ := path.result hbias
  have hp' : Refines x i (result cs spec.peak) {peak} := fun _ h => (hp _).mp h
  have hn' : Refines x i (result cs spec.offset) {n} := fun _ h => (hn _).mp h
  cases p
  · simp only [Bool.false_eq_true,↓reduceIte,Graph.repeated,Bool.and_eq_true,beq_iff_eq] at hrep
    obtain ⟨⟨⟨hd,hm⟩,hf⟩,ha⟩ := hrep
    obtain ⟨old,diff,delta,hprev',hminus,hprod,hdelta'⟩ := s.delta path hp' hd
    obtain ⟨m,hcur,hm'⟩ := path.result hm
    obtain ⟨a,hfactor,ha'⟩ := path.result ha
    have hnorm := selected (spec:=spec) (Refines.reg hprev') (normalized (spec:=spec) hp') hdelta'
    obtain ⟨z,hz,ho⟩ := bias (p := false) (cs := cs) s hnorm hbias'
    obtain ⟨l,w,k,hl,hw,hk,hsel⟩ := ha'.ternary
    have hthr : k = threshold.apply [delta,0xc1000000] :=
      Refines.binary rfl hdelta' (.imm _) hk
    have haeq : a = select delta 0x3f800000 w := by
      rw [Origin.determined rfl hsel,hl.imm,hthr]
      rfl
    refine ⟨old,m,a,n,⟨peak,_,z,s.peak (fun _ => hprev') hpeak',?_,hz,ho⟩,
      fun _ => hprev',snapshot hreg hcur,fun _ => snapshot hf hfactor,hn'⟩
    exact ⟨diff,delta,w,hminus,hprod,hdelta'.approx hw,
      selected (spec:=spec) (.reg hprev') hp' hdelta' hm',haeq,rfl⟩
  · have hr := normalized (spec:=spec) hp'
    obtain ⟨z,hz,ho⟩ := bias (p := true) (cs := cs) s hr hbias'
    refine ⟨0xff800000,peak,0x3f800000,n,⟨peak,_,z,s.peak (by simp) hpeak',
      ⟨rfl,rfl,rfl,rfl⟩,hz,ho⟩,by simp,snapshot hreg hp,by simp,hn'⟩

end Lachesis.FA4.Out.Softmax
