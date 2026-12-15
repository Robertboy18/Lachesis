import Proofs.FA4.Flow.Inspect
import Proofs.FA4.Parameters

/-! # Projecting individual checks and their evaluated operands -/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc paramGeneric)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {f : Profile ℓ runs} {i pc base : Nat} {r : StepOut Loc}
  {s : Slice} {a : Frame} {l : Log} {c : Call} {w x y : Bool} {table : Census}

structure Labels (a : Frame) (l : Log) : Prop where
  alloc : allocCheck a l
  meetings : Meetings.inspect a l
  protocol : Protocol.inspect a l
  matrix : Matrix.inspect a l
  stats : Stats.inspect a l
  total : ∀ {pc c}, (pc,some c) ∈ l → dispatch pc c

theorem labels (h : inspect a l) : Labels a l := by
  simp only [inspect,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  exact ⟨ha,hb,hc,hd,he,fun {_ _} hm => List.all_eq_true.mp hf _ hm⟩

theorem tests : Checks (inspectAll table) d inspect :=
  fun {_ _ _ _ _} h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem allocation : Checks (inspectAll table) d allocCheck :=
  fun {_ _ _ _ _} h => (labels (tests h)).alloc

theorem Book.check (h : Book (inspectAll table) d f) {test : Check}
    (le : ∀ {a l}, Labels a l → test a l) : View test d f :=
  h.view (fun {_ _ _ _ _} hi => le (labels (tests hi)))

theorem Book.points (h : Book (inspectAll table) d f) : ProgressPoints d f :=
  h.progress (table := table) fun {_ _ _ _ _} h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem Slice.Expected.labels (h : s.Expected (inspectAll table) ℓ d base t w l) :
    Labels (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l := by
  obtain ⟨_,_,_,hi⟩ := h
  exact Cut.labels (tests hi)

theorem dispatch_cases (h : dispatch pc c) :
    Protocol.handles c.tag ∨ Matrix.handles c.tag ∨ Meetings.handles c.tag ∨
    Stats.handles pc c.tag ∨ resource pc ∨ simple c ∨ c.tag = .store .global 4 1 := by
  simpa [dispatch,or_assoc] using h

theorem simple_ok (h : simple c) (ρ : Valuation) : Simple (c.eval ρ) := by
  obtain ⟨tag,args⟩ := c
  cases tag <;> try contradiction
  · rename_i sp k n
    cases sp <;> try contradiction
    rename_i sp
    cases sp <;> try contradiction
    exact .inl ⟨k,n,rfl⟩
  · obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
    have ha : args = [.lit (paramGeneric + (i+1)*262144)] := beq_iff_eq.mp he
    subst args
    exact .inr (.inr ⟨rfl,i,hi,rfl⟩)
  · exact .inr (.inl rfl)

theorem Parameter.protocol (h : Parameter d r) (cta : Nat) : Records cta none r := by
  refine ⟨?_,by simp [h.1]⟩
  intro z hz e he
  rcases h.2 z hz e he with rfl | ⟨ls,v,rfl,hl⟩
  · trivial
  refine ⟨fun l hm => ?_,trivial⟩
  obtain ⟨_,_,_,rfl⟩ := hl l hm
  trivial

end Lachesis.FA4.Cut
