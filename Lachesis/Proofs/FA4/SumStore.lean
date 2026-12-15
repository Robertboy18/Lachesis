import Proofs.FA4.Point
import Proofs.FA4.Scalar
import Proofs.FA4.Protocol.Records

/-! # The two conditional LSE stores in a correction lane's tail -/

namespace Lachesis.FA4

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

def SumStore (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) (p : Point) (r : StepOut Loc) : Prop :=
  ∃ i k, t.2.val / 128 = 2 ∧ p = ⟨i+1,keys ℓ,4772+8*k⟩ ∧
    LseWrite ℓ d (work ℓ t.1 i) (128*k + t.2.val%128) r

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {p : Point} {r : StepOut Loc}

theorem SumStore.protocol (h : SumStore ℓ d t p r) : Records t.1 none r := by
  obtain ⟨_,_,_,_,_,_,rfl,hm⟩ := h
  refine ⟨?_,by simp⟩
  intro s hs e he
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp he
  refine ⟨fun l hl => ?_,trivial⟩
  obtain ⟨_,_,ha⟩ := hm l hl
  obtain ⟨_,_,rfl⟩ := allocLoc_heap ha
  trivial

end Lachesis.FA4
