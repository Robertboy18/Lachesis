import Proofs.FA4.Flow.Resources
import Proofs.FA4.Warp.Records

/-! # The allocator instructions' shared, Tensor Memory and resource footprints -/

namespace Lachesis.FA4.Cut

open Lachesis.Front (KLaunch KDecoded Loc rectangle mem_rectangle rectangle_nonempty)
open Lachesis.Flow (State)

attribute [local irreducible] rectangle slot

def Managed (c : Nat) (l : Loc) : Prop :=
  l = .alloc c ∨ l ∈ slot c ∨ (∃ row col, l = .cell c row col) ∨ ∃ w m, l = .meet c w m

private theorem alloc_managed (c : Nat) : Managed c (.alloc c) :=
  .inl rfl

private theorem meet_managed (c w m : Nat) : Managed c (.meet c w m) :=
  .inr (.inr (.inr ⟨w,m,rfl⟩))

private theorem slot_managed (c : Nat) : ∀ l ∈ slot c, Managed c l :=
  fun _ h => .inr (.inl h)

private theorem slot_ne_nil (c : Nat) : slot c ≠ [] := by
  simp [slot]

private theorem rectangle_managed (c a m n : Nat) : ∀ l ∈ rectangle c a m n, Managed c l := by
  intro l hl
  obtain ⟨row,_,col,_,rfl⟩ := mem_rectangle.mp hl
  exact .inr (.inr (.inl ⟨row,a+col,rfl⟩))

private theorem sync_managed {env : Env Nat Loc} {c w : Nat} {v : State}
    {x : Nat} {ord : Bool} {mt : Meet} (hm : env.meet = .meet c w) :
    ∀ s ∈ syncEvs env v x ord mt, ∀ e ∈ s,
      (∀ l ∈ e.fp, Managed c l) ∧ (∀ a, e = .acc a → a.fp ≠ []) := by
  simp [syncEvs,meetEv,Ev.fp,hm,meet_managed]

attribute [local simp] alloc_managed meet_managed slot_ne_nil

theorem managed_record {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {t : Thread ℓ} {f : Profile ℓ runs} {i : Nat} {r : StepOut Loc}
    (H : Allocator.Trace d f) (hr : (runs t)[i]? = some r) (hp : resource (f.pos t i).pc) :
    Records t.1 none r ∧ r.unit = [] ∧
    ∀ s ∈ r.own, ∀ e ∈ s, (∀ l ∈ e.fp, Managed t.1 l) ∧ (∀ a, e = .acc a → a.fp ≠ []) := by
  have hm : (ℓ.env d t.1 t.2).meet = .meet t.1 (t.2.val / 32) := rfl
  simp only [resource,Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · obtain ⟨_,_,_,_,hg⟩ := H.grants hr hp
    refine ⟨Grant.protocol hg, ?_⟩
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := hg
    refine ⟨rfl,List.forall_mem_append.mpr ⟨sync_managed hm,?_⟩⟩
    by_cases hl : (ℓ.env d t.1 t.2).leads
    · simp [grantStages,hl,Ev.fp,hm,rectangle_nonempty]
      exact ⟨rectangle_managed _ _ _ _,slot_managed _⟩
    · simp [grantStages,hl,Ev.fp,hm]
  · obtain ⟨_,_,_,rfl⟩ := H.load hr hp
    refine ⟨Allocator.readSlot_protocol, ?_⟩
    simpa [Allocator.readSlot,Ev.fp] using slot_managed t.1
  · obtain ⟨_,_,_,hg⟩ := H.give hr hp
    refine ⟨GiveUp.protocol hg, ?_⟩
    obtain ⟨_,_,rfl⟩ := hg
    refine ⟨rfl,List.forall_mem_append.mpr ⟨sync_managed hm,?_⟩⟩
    by_cases hl : (ℓ.env d t.1 t.2).leads <;> simp [hl,Ev.fp]
  · obtain ⟨_,_,hf⟩ := H.free hr hp
    refine ⟨Allocator.Release.protocol hf, ?_⟩
    obtain ⟨_,_,⟨_,_,_,_,rfl⟩ | ⟨⟨_,_,rfl⟩,_⟩⟩ := hf
    · refine ⟨rfl,List.forall_mem_append.mpr ⟨sync_managed hm,?_⟩⟩
      by_cases hl : (ℓ.env d t.1 t.2).leads
      · simp [hl,Ev.fp,rectangle_nonempty]
        exact rectangle_managed _ _ _ _
      · simp [hl]
    · simp [Ev.fp]

end Lachesis.FA4.Cut
