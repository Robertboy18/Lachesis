import Proofs.FA4Clc.Steer.Bind

/-! # The next control case for arbitrary signed tile sizes -/

namespace Lachesis.FA4Clc.Proof.Work
open Flow Flow.Barriers Front

variable {ℓ : KLaunch} (w : Work ℓ) (t i : Nat)

def part : Part :=
  if i = 0 then .peel else if i ≤ w.masks t then .masked else .plain

def following :=
  if i < w.extra t then w.part t (i+1) else .answer (decide (t < w.stream.extra))

theorem iter : (w.following t i).iter = decide (i < w.extra t) := by
  unfold following part
  rw [Bool.eq_iff_iff]
  simp only [Part.iter,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

theorem isTail : (w.following t i).tail = decide (w.extra t ≤ i) := by
  unfold following part
  split_ifs <;> simp_all [Part.tail]

theorem masked : (w.following t i == .masked) = decide (i < w.masks t) := by
  unfold following part extra
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  grind

theorem plain : w.following t i = .plain ↔ w.masks t ≤ i ∧ i < w.extra t := by
  unfold following part
  grind

theorem follow : w.following t i ∈ follows (w.part t i) := by
  unfold following part
  split_ifs <;> simp [follows] <;> omega

theorem legal_counters :
    w.Counters t i (w.part t i) (w.following t i) (if i < w.extra t then i+1 else 0) := by
  intro hit
  rw [iter,decide_eq_true_eq] at hit
  rw [ite_eq_left hit]
  refine ⟨hit,rfl,?_,?_⟩
  · simp only [part]
    split_ifs <;> simp_all
  intro b
  have h := (w.plain t i).mp b
  refine ⟨?_,h.1⟩
  unfold part
  split_ifs <;> simp <;> omega

end Lachesis.FA4Clc.Proof.Work
