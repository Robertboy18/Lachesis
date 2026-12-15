import Proofs.FA4.Staging.Trace

/-! # Reconstructing staging operations from their program counters -/

namespace Lachesis.FA4.Staging

def Op.ofPC (pc : Nat) : Option Op :=
  match pc with
  | 315 | 452 => some (.load (.kv false) 0)
  | 325 | 462 => some (.load (.kv false) 1)
  | 409 | 490 => some (.load (.kv true) 0)
  | 419 | 500 => some (.load (.kv true) 1)
  | 342 => some (.load (.q 0) 0)
  | 352 => some (.load (.q 0) 1)
  | 375 => some (.load (.q 1) 0)
  | 385 => some (.load (.q 1) 1)
  | 205 => some (.store 0 0)
  | 208 => some (.store 0 1)
  | 213 => some (.store 1 0)
  | 215 => some (.store 1 1)
  | 209 => some (.commit 0)
  | 216 => some (.commit 1)
  | 217 => some (.wait 0)
  | 221 => some (.wait 1)
  | 218 => some (.proxy true 0)
  | 222 => some (.proxy true 1)
  | 4387 => some (.proxy false 0)
  | 4747 => some (.proxy false 1)
  | _ =>
    if 4081 ≤ pc ∧ pc ≤ 4746 then
      let off := (pc-4081)%360
      some (.vector ((pc-4081)/360) (2*(off/43)+(if off%43 < 3 then 0 else 1)))
    else none

variable {k t j : Nat} {w : Bool}

theorem Op.ofPC_pc {op : Op} (h : op.valid k t w j) :
    Op.ofPC (op.pc j) = some op := by
  rcases op with ⟨⟨g⟩|⟨_|_⟩,u⟩|⟨g,u⟩|⟨g,y⟩|⟨_|_,g⟩|g|g <;>
    simp only [Op.valid,Source.valid] at h
  · obtain ⟨_,_,⟨hg,_⟩,hu⟩ := h
    interval_cases g <;> interval_cases u <;> rfl
  · obtain ⟨_,_,_,hu⟩ := h
    interval_cases u <;> by_cases hj : j = 0 <;> simp only [Op.pc,Source.loadPC,hj,↓reduceIte] <;> rfl
  · obtain ⟨_,_,_,hu⟩ := h
    interval_cases u <;> by_cases hj : j = 0 <;> simp only [Op.pc,Source.loadPC,hj,↓reduceIte] <;> rfl
  · obtain ⟨_,_,_,hg,hu⟩ := h
    interval_cases g <;> interval_cases u <;> rfl
  · obtain ⟨_,_,hg,hy⟩ := h
    have vec : ∀ x : Fin 2, ∀ i : Fin 16,
        Op.ofPC ((Op.vector x i).pc 0) = some (.vector x i) := by decide
    exact vec ⟨_,hg⟩ ⟨_,hy⟩
  all_goals obtain ⟨_,_,hg⟩ := h; interval_cases g <;> rfl

end Lachesis.FA4.Staging
