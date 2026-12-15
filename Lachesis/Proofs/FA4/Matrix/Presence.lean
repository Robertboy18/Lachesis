import Proofs.FA4.Matrix.Projection
import Proofs.FA4.Matrix.Candidates

/-!
# Coverage on every inspected path

Both branches of a correction decision have a checked path. The fences and
waits that surround a rescaling are required only in the branch containing it.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

attribute [local irreducible] candidates

variable {a : Cut.Frame} {l : Log} {pc : Nat} {c : Option Call}

structure Observed (a : Cut.Frame) (l : Log) (pc : Nat) (c : Option Call) : Prop where
  prod : multiply a pc → c = some (productCall a pc)
  lane : transfer a pc → c = some (laneCall a.t pc) ∧ ∀ u ∈ endpoints pc, present l u
  staging : ∀ {x}, stageOp a pc = some x → ∃ y, c = some y ∧ x.matches a y
  mark : ∀ {m}, marker pc = some m → c = some m.call
  sync : marker pc = some .sync → mustMark a pc
  classified : ∀ {z}, c = some z → handles z.tag → multiply a pc ∨ transfer a pc ∨ (stageOp a pc).isSome

theorem observed (hi : inspect a l) (hm : (pc,c) ∈ l) : Observed a l pc c := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at hi
  have h : accepts a l pc c := hi.1 (pc,c) hm
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp,hl⟩,hs⟩,hx⟩,hw⟩,ht⟩ := h
  constructor
  · intro he
    simpa [he] using hp
  · intro he
    simpa [he,List.all_eq_true] using hl
  · intro x he
    cases c <;> simp [he] at hs ⊢
    exact hs
  · intro m he
    simpa [he] using hx
  · intro he
    simpa [he] using hw
  · rintro z rfl he
    simpa [he,or_assoc] using ht

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {s : Slice} {p : Point}

theorem prior (hl : Cut.Listed d f t s l) (hp : present l pc) : f.Prior d t (s.pos pc) := by
  obtain ⟨z,hz,e⟩ := List.any_eq_true.mp hp
  rw [← beq_iff_eq.mp e]
  exact hl z hz

private theorem at_needed (H : Cut.View inspect d f) (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (h : needed (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) pc) :
    f.Prior d t (s.pos pc) := by
  obtain ⟨l,hi,hl⟩ := H.visit t s hs
  apply prior hl
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at hi
  have hp := hi.2 _ (candidate h)
  simpa [h] using hp

private theorem valid_product (h : multiplyAt ℓ t w p) :
    (Slice.mk p.outer p.inner).Valid (passes ℓ t.1) (keys ℓ) t.2 := by
  obtain ⟨hn,ht,_,ho,_,_,hz,he⟩ := h
  have hj := congrArg Point.inner he
  simp only [Part.site] at hj
  simp only [Slice.Valid,Cut.multi,Bool.or_eq_true,decide_eq_true_eq]
  have : (Part.ofPC p.pc).isPV.toNat ≤ 1 := by cases (Part.ofPC p.pc).isPV <;> decide
  omega

private theorem valid_lane (h : transferAt ℓ t p) :
    (Slice.mk p.outer p.inner).Valid (passes ℓ t.1) (keys ℓ) t.2 := by
  obtain ⟨hn,ho,hv,he⟩ := h
  have hj := congrArg Point.inner he
  simp only [Lane.site] at hj
  simp only [Slice.Valid,Cut.multi,Bool.or_eq_true,decide_eq_true_eq]
  unfold Lane.valid at hv
  cases e : (Lane.ofPC t.2 p.pc).op <;> simp only [e] at hv hj <;> omega

theorem prior_required (H : Cut.View inspect d f) (h : required ℓ t (f.wins t) p) :
    f.Prior d t p := by
  have hs := Or.elim h valid_product fun e => valid_lane e.1
  apply at_needed (pc := p.pc) H hs
  simp only [needed,Bool.or_eq_true,Bool.and_eq_true,multiply_iff hs,transfer_iff hs,decide_eq_true_eq]
  exact .inl (.inl h)

theorem prior_mark (H : Cut.View inspect d f) (h : mandatory ℓ t p) : f.Prior d t p := by
  have hs : (Slice.mk p.outer p.inner).Valid (passes ℓ t.1) (keys ℓ) t.2 := by
    obtain ⟨ho,hn,_,he⟩ := h
    unfold Site.stage at he
    simp only [Slice.Valid,Cut.multi,Bool.or_eq_true,decide_eq_true_eq]
    split_ifs at he <;> omega
  apply at_needed (pc := p.pc) H hs
  simp only [needed,Bool.or_eq_true]
  exact .inl (.inr ((mustMark_iff hs).mpr h))

theorem prior_staging (H : Cut.View inspect d f) (h : Staging.required ℓ t (f.wins t) p) :
    f.Prior d t p := by
  obtain ⟨op,h⟩ := h
  have hs : (Slice.mk p.outer p.inner).Valid (passes ℓ t.1) (keys ℓ) t.2 := by
    obtain ⟨ho,hn,hv,_⟩ := h
    rcases op with ⟨⟨_⟩|⟨_⟩,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_|_,_⟩|_|_ <;>
      simp only [Staging.Op.valid,Staging.Source.valid] at hv <;>
      simp only [Slice.Valid,Cut.multi,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] <;> omega
  apply at_needed (pc := p.pc) H hs
  simp only [needed,Bool.or_eq_true]
  exact .inr (Option.isSome_iff_exists.mpr ⟨op,(stageOp_iff hs).mpr h⟩)

theorem endpoints_mem {u} (h : rescale pc u) : u ∈ endpoints pc := by
  unfold rescale at h
  unfold endpoints
  split_ifs <;> simp <;> omega

end Lachesis.FA4.Matrix
