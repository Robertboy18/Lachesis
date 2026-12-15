import Proofs.FA4.Output.Soft.Center

/-!
# The probability words before half conversion

Retain both lanes of every packed operation and the same common argument at
each use. The polynomial uses one clipped pair, one round-down addition and
one residual. Neither an approximate nor an unspecified result is re-chosen
when the program uses the same register twice.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Flow.Origin (Refines Gives result)
open Lachesis.Front (KDecoded KLaunch Loc)

def dup (n : Nat) := cat 32 n n

def element (u l : Nat) := bits u (32*l) 32

def Expand (packedX p₀ p₁ : Nat) : Prop :=
  ∃ l h r e f y,
    (pick 2).gives [element packedX 0,0xc2fe0000] l ∧
    (pick 2).gives [element packedX 1,0xc2fe0000] h ∧
    (packed .add .rm).gives [cat 32 h l,dup 0x4b400000] r ∧
    (packed .sub).gives [r,dup 0x4b400000] e ∧
    (packed .sub).gives [cat 32 h l,e] f ∧
    y ∈ (packed .fma).image (Graph.horner AluOp.image (fun c => {dup c}) {f}) ∧
    p₀ = Graph.shifted AluOp.apply id id (element r 0) (element y 0) ∧
    p₁ = Graph.shifted AluOp.apply id id (element r 1) (element y 1)

def Pair (scale : Nat) (scores : Nat → Nat) (offset k p₀ p₁ : Nat) : Prop :=
  ∃ u, (packed .fma).gives [cat 32 (scores (2*k+1)) (scores (2*k)),dup scale,dup offset] u ∧
    if emulated k then Expand u p₀ p₁ else
      Float.Holds .ex2 true [element u 0] p₀ ∧ Float.Holds .ex2 true [element u 1] p₁

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c} {x : ThreadTape d runs t}
  {i k u n m p₀ p₁ : Nat} {S : Nat → Nat} {p : Bool} {cs : List Line} {cut : Nat → Bool}

/-- Either exponential path produces two complete 32-bit operands. -/
theorem Pair.width {scale : Nat} (h : Pair scale S n k p₀ p₁) : p₀ < 2^32 ∧ p₁ < 2^32 := by
  obtain ⟨_,_,he⟩ := h
  split at he
  · obtain ⟨_,_,_,_,_,_,-,-,-,-,-,-,rfl,rfl⟩ := he
    exact ⟨Nat.mod_lt _ (by decide : 0 < 2^32),Nat.mod_lt _ (by decide : 0 < 2^32)⟩
  · exact ⟨he.1.1,he.2.1⟩

private theorem coeff (x : ThreadTape d runs t) (i n : Nat) :
    Refines x i (Graph.coeff n) {dup n} :=
  .pack (.mov (.imm _)) (.mov (.imm _)) _

private theorem clipped {l z : Nat} (h : Refines x i (result cs (Graph.fma cs k)) {u})
    (hg : Gives x i (.alu (pick 2) [Graph.half cs k l,imm 0xc2fe0000]) z) :
    (pick 2).gives [element u l,0xc2fe0000] z := by
  obtain ⟨a,_,ha,hb,hg⟩ := hg.binary
  have he : a = element u l := h.part _ _ ha
  rwa [he,hb.imm] at hg

private theorem horner (h : Refines x i (result cs (Graph.fraction cs k)) {n}) :
    Refines x i (.alu (packed .fma)
      (Graph.horner Origin.alu Graph.coeff (result cs (Graph.fraction cs k))))
      ((packed .fma).image (Graph.horner AluOp.image (fun c => {dup c}) {n})) := by
  have ha := Refines.alu (packed .fma) (.cons (coeff x i 0x3d9df09d)
    (.cons h (.cons (coeff x i 0x3e6906a4) .nil)))
  have hb := Refines.alu (packed .fma) (.cons ha (.cons h (.cons (coeff x i 0x3f31f519) .nil)))
  exact .alu _ (.cons hb (.cons h (.cons (coeff x i 0x3f800000) .nil)))

private theorem expanded (hr : Refines x i (result cs (Graph.rounding cs k)) {n})
    (hm : Refines x i (result cs (Graph.poly cs k)) {m}) (l : Nat) :
    Refines x i (Graph.expand cs k l)
      {Graph.shifted AluOp.apply id id (element n l) (element m l)} :=
  .mov (.binary rfl (.binary rfl (.mov (.part hr _ _)) (.imm 23)) (.mov (.part hm _ _)))

private theorem polynomial (path : Origin.Segment x i cs)
    (h : Graph.polynomial cs k (Origin.tables cut cs)) (hu : Refines x i (result cs (Graph.fma cs k)) {u})
    (h₀ : Gives x i (Graph.expand cs k 0) p₀) (h₁ : Gives x i (Graph.expand cs k 1) p₁) :
    Expand u p₀ p₁ := by
  simp only [Graph.polynomial,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc,hr⟩,hf⟩,hy⟩ := h
  obtain ⟨clippedX,hc',hclip⟩ := path.result hc
  obtain ⟨l,h,hl,hh,rfl⟩ := hclip.pack
  obtain ⟨r,hr',hadd⟩ := path.result hr
  obtain ⟨f,hf',hsub⟩ := path.result hf
  obtain ⟨y,hy',hpoly⟩ := path.result hy
  have hr'' : Refines x i (result cs (Graph.rounding cs k)) {r} := fun _ h => (hr' _).mp h
  have hf'' : Refines x i (result cs (Graph.fraction cs k)) {f} := fun _ h => (hf' _).mp h
  have hy'' : Refines x i (result cs (Graph.poly cs k)) {y} := fun _ h => (hy' _).mp h
  obtain ⟨v,w,hv,hw,hadd⟩ := hadd.binary
  have hw' : w = dup 0x4b400000 := coeff x i _ hw
  rw [(hc' v).mp hv,hw'] at hadd
  obtain ⟨q,e,hq,he,hsub⟩ := hsub.binary
  obtain ⟨a,z,ha,hz,hsub'⟩ := he.binary
  have hz' : z = dup 0x4b400000 := coeff x i _ hz
  rw [(hc' q).mp hq] at hsub
  rw [(hr' a).mp ha,hz'] at hsub'
  exact ⟨l,h,r,e,f,y,clipped (l := 0) hu hl,clipped (l := 1) hu hh,hadd,hsub',hsub,horner hf'' hpoly,
    expanded hr'' hy'' 0 h₀,expanded hr'' hy'' 1 h₁⟩

private theorem Visit.products (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S)
    (hk : k < 64) (p : Bool) :
    Refines x i (Graph.scores p k) {cat 32 (Softmax.score ℓ p S (2*k+1)) (Softmax.score ℓ p S (2*k))} := by
  cases p
  · exact fun _ h' => (v.pair h hk h').1
  · exact Refines.pack (fun _ h' => v.scalar s h (by omega) h') (fun _ h' => v.scalar s h (by omega) h') _

/-- The two P32 words are the operands of a conversion in the given run.
The conversion of two source registers places the first word in the high half. -/
def Consumed (x : ThreadTape d runs t) (i : Nat) (cs : List Line) (k p₀ p₁ : Nat) : Prop :=
  let j := i + Graph.cvt cs k
  ∃ as r y, cs[Graph.cvt cs k]? = some (none,.alu convert r as) ∧
    as.mapM ((x.st j).val ((ℓ.prog d).env t)) = some [p₁,p₀] ∧
    (x.st (j+1)).regs r = some y ∧ convert.gives [p₁,p₀] y

theorem Visit.column (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S) (hk : k < 64)
    (path : Origin.Segment x i cs) (hg : Graph.column cs p k (Origin.tables cut cs))
    (hoff : Refines x i (result cs (Graph.offset p)) {n}) :
    ∃ p₀ p₁, Pair (arg ℓ 9 0 4) (Softmax.score ℓ p S) n k p₀ p₁ ∧ Consumed x i cs k p₀ p₁ := by
  simp only [Graph.column,Bool.and_eq_true] at hg
  obtain ⟨⟨hf,hpoly⟩,hc⟩ := hg
  obtain ⟨u,hu,hfma⟩ := path.result hf
  obtain ⟨aa,bb,cc,ha,hb,hc',hfma⟩ := hfma.ternary
  have ha' := Set.mem_singleton_iff.mp (v.products s h hk p ha)
  have hb' : bb = dup (arg ℓ 9 0 4) := Refines.reg s.pack hb
  have hc'' : cc = dup n := hoff.pack hoff 32 hc'
  rw [ha',hb',hc''] at hfma
  obtain ⟨as,r,ns,y,hcvt,hns,hs,hy,hconv⟩ := path.operands hc
  obtain ⟨p₁,_,h₁,hrest,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨p₀,_,h₀,hnil,rfl⟩ := List.forall₂_cons_left_iff.mp hrest
  cases hnil
  refine ⟨p₀,p₁,⟨u,hfma,?_⟩,as,r,y,hcvt,hns,hy,hconv⟩
  have hu' : Refines x i (result cs (Graph.fma cs k)) {u} := fun _ h => (hu _).mp h
  cases he : emulated k <;> simp only [Graph.probability,he,Bool.false_eq_true,↓reduceIte] at h₀ h₁ hpoly ⊢
  · exact ⟨(hu'.part (32*0) 32).approx h₀,(hu'.part (32*1) 32).approx h₁⟩
  · exact polynomial path hpoly hu' h₀ h₁

theorem Visit.probabilities (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S)
    (hd : Front.decodeKernelText text = .ok d) :
    let peel := b.z == 0
    let cs := code d peel
    let Y := Softmax.score ℓ peel S
    ∃ old m a n, ∃ P : Nat → Nat, Center peel (arg ℓ 9 0 4) Y old m a n ∧ Register x i cs peel old m a n ∧
      ∀ k < 64, Pair (arg ℓ 9 0 4) Y n k (P (2*k)) (P (2*k+1)) ∧
        Consumed x i cs k (P (2*k)) (P (2*k+1)) := by
  intro peel cs Y
  have hg := Graph.checked hd peel
  simp only [Graph.valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hg
  obtain ⟨old,m,a,n,hc,hr⟩ := v.center s h v.path hg.1
  have hh (k : Nat) : ∃ u z, k < 64 →
      Pair (arg ℓ 9 0 4) Y n k u z ∧ Consumed x i cs k u z := by
    by_cases hk : k < 64
    · obtain ⟨u,z,hu⟩ := v.column s h hk v.path (hg.2 k hk) hr.bias
      exact ⟨u,z,fun _ => hu⟩
    · exact ⟨0,0,fun h' => (hk h').elim⟩
  choose lo hi hs using hh
  refine ⟨old,m,a,n,fun j => if j%2 = 0 then lo (j/2) else hi (j/2),hc,hr,?_⟩
  intro k hk
  simp only [show 2*k%2 = 0 by omega,show (2*k+1)%2 = 1 by omega,
    show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,↓reduceIte]
  exact hs k hk

#print axioms Visit.probabilities

end Lachesis.FA4.Out.Softmax
