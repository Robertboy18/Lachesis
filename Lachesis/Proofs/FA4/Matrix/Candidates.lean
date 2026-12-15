import Proofs.FA4.Matrix.Inspect

/-! # Soundness of pruning the PC search -/

namespace Lachesis.FA4.Matrix

open Lachesis.Flow
open Cut (Frame)

variable {a : Frame} {pc : Nat}

private theorem candidate_mark (h : (marker pc).isSome) : pc ∈ candidates := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ?_,by simp [h]⟩
  unfold marker at h
  split at h <;> first | decide | contradiction

private theorem candidate_product (h : multiply a pc) : pc ∈ candidates := by
  simp only [multiply,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,_,hg,hj,_,hp⟩ := h
  have he := congrArg Point.pc hp
  simp only [Part.site,Part.pc] at he
  dsimp only at hg hj
  generalize (if (Part.ofPC pc).isPV then _ else _) = edge at he
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_range.mpr
    unfold Part.code at he
    split_ifs at he <;> omega
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  left; left; right
  exact ⟨hj,by cases edge <;> tauto⟩

private theorem lane_pc (t pc z : Nat) :
    (Lane.ofPC t pc).pc z = (Lane.ofPC 0 pc).pc z ∧ (Lane.ofPC t pc).j = (Lane.ofPC 0 pc).j := by
  unfold Lane.ofPC
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl⟩

private theorem lane_bound {b : Lane} {z t : Nat} (h : b.valid 2 t z) :
    b.pc z < 4803 ∧ b.j < 8 := by
  rcases b with ⟨_|_|_|_|_,_,_⟩ <;> simp [Lane.pc,Lane.valid] at h ⊢ <;> (try split_ifs) <;> omega

private theorem candidate_transfer (h : transfer a pc) : pc ∈ candidates := by
  simp only [transfer,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,_,hv,hp⟩ := h
  have he := congrArg Point.pc hp
  obtain ⟨hb,hj⟩ := lane_bound hv
  simp only [Lane.site] at he
  rw [← he] at hb
  rw [(lane_pc _ _ 0).2] at hj
  rw [(lane_pc _ _ _).1] at he
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hb,?_⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  left; right
  refine ⟨hj,?_⟩
  generalize laneKey _ = z at he
  by_cases hz : z = 0
  · exact .inl (hz ▸ he.symm)
  right
  simpa [Lane.pc,hz] using he.symm

private theorem op_bound {op : Staging.Op} {t z : Nat} {w : Bool}
    (h : op.valid 2 t w z) : op.pc z < 4803 ∧ (op.pc 0 = op.pc z ∨ op.pc 1 = op.pc z) := by
  rcases op with ⟨⟨_⟩|⟨_|_⟩,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_|_,_⟩|_|_ <;>
    simp [Staging.Op.pc,Staging.Source.loadPC,Staging.Source.valid,Staging.Op.valid] at h ⊢ <;>
    (try split_ifs) <;> omega

private theorem candidate_staging (h : (stageOp a pc).isSome) : pc ∈ candidates := by
  obtain ⟨op,hop⟩ := Option.isSome_iff_exists.mp h
  unfold stageOp Staging.site at hop
  split at hop <;> try contradiction
  rw [Option.filter_eq_some_iff,decide_eq_true_eq] at hop
  obtain ⟨ho,hv,he⟩ := hop
  obtain ⟨hb,hs⟩ := op_bound hv
  rw [← he] at hb hs
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hb,?_⟩
  rw [Bool.or_eq_true]
  right
  simpa [ho] using hs

theorem candidate (h : needed a pc) : pc ∈ candidates := by
  simp only [needed,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((h | ⟨h,_⟩) | h) | h
  · exact candidate_product h
  · exact candidate_transfer h
  · simp only [mustMark,Bool.and_eq_true] at h
    exact candidate_mark h.1.2
  · exact candidate_staging h

end Lachesis.FA4.Matrix
