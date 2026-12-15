import Proofs.Kit.Value.Registers.Origin
import Proofs.Kit.Value.Packed

/-!
# One scalar dependency through a packed binary operation

Follow a single part of the result back through the two operand packs.
Neither the width nor the value of an unobserved neighbour is needed.
-/

namespace Lachesis.Flow.Origin

open Lachesis.Float (f32 packed_lane)

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i a b k n : Nat} {p q u v : Origin}

private theorem cat_part (hi : i < 2) :
    bits (cat k b a) (k*i) k = (if i = 0 then a else b) % 2^k := by
  have h := bits_cat hi (Nat.mod_lt a (Nat.two_pow_pos k)) (Nat.mod_lt b (Nat.two_pow_pos k))
  simpa only [cat,Nat.mod_mod,apply_ite (fun j => j % 2^k)] using h

theorem Gives.part_input (h : Gives x base (.alu (.pack k) [p,q]) n) (hi : i < 2) :
    ∃ y, Gives x base (if i = 0 then p else q) y ∧ bits n (k*i) k = y % 2^k := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.pack
  rw [cat_part hi]
  split
  · exact ⟨_,ha,rfl⟩
  · exact ⟨_,hb,rfl⟩

theorem Gives.binary_lane {o : Float.Arith} {m : Float.Mode} {ftz sat : Bool}
    (h : Gives x base (.part (.alu (.flt o f32 2 m ftz sat)
      [.alu (.pack 32) [p,q], .alu (.pack 32) [u,v]]) (32*i) 32) n)
    (hi : i < 2) :
    ∃ y z, Gives x base (if i = 0 then p else q) y ∧ Gives x base (if i = 0 then u else v) z ∧
      (AluOp.flt o f32 1 m ftz sat).gives [y%2^32,z%2^32] n := by
  obtain ⟨_,hm,rfl⟩ := gives_part.mp h
  obtain ⟨_,_,h₁,h₂,hg⟩ := hm.binary
  obtain ⟨y,hy,ey⟩ := h₁.part_input hi
  obtain ⟨z,hz,ez⟩ := h₂.part_input hi
  exact ⟨y,z,hy,hz,by simpa only [List.map_cons,List.map_nil,ey,ez] using packed_lane hg hi⟩

#print axioms Gives.part_input
#print axioms Gives.binary_lane

end Lachesis.Flow.Origin
