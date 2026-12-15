import Proofs.Kit.Copy
import Mathlib.Data.List.Nodup

/-! # Uniqueness within a clipped tensor copy -/

namespace Lachesis

/-- The two destinations of a copy are disjoint. The completion signal
is a read-modify-write, so it cannot be either data write. -/
theorem tileRec.unique {L : Type} {src dst mb fill : List L} {k : Nat}
    {v w : Val} {l : L} (h : (dst ++ fill).Nodup) :
    ∀ (u i j : Nat) (a b : Access L Nat .unit),
      ((tileRec src dst mb fill k v w).unit[u]?).bind (·[i]?) = some a →
      ((tileRec src dst mb fill k v w).unit[u]?).bind (·[j]?) = some b →
      l ∈ a.fp → l ∈ b.fp → a.op.writes → b.op.writes → ¬a.op.reads → ¬b.op.reads → i = j := by
  intro u i j a b hi hj ha hb wa wb ra rb
  have locate {x : Nat} {z : Access L Nat .unit}
      (hz : ((tileRec src dst mb fill k v w).unit[u]?).bind (·[x]?) = some z)
      (hl : l ∈ z.fp) (hw : z.op.writes) (hr : ¬z.op.reads) :
      (x = 1 ∧ l ∈ dst) ∨ (x = 3 ∧ l ∈ fill) := by
    cases u with
    | succ _ => simp [tileRec] at hz
    | zero =>
      match x with
      | 0 => cases hz; contradiction
      | 1 => cases hz; exact .inl ⟨rfl,hl⟩
      | 2 => cases hz; exact (hr rfl).elim
      | 3 =>
        by_cases e : fill.isEmpty
        · simp [tileRec,e] at hz
        · simp [tileRec,e] at hz
          subst z
          exact .inr ⟨rfl,hl⟩
      | n+4 => by_cases e : fill.isEmpty <;> simp [tileRec,e] at hz
  rcases locate hi ha wa ra with ⟨rfl,h₁⟩ | ⟨rfl,h₁⟩ <;>
    rcases locate hj hb wb rb with ⟨rfl,h₂⟩ | ⟨rfl,h₂⟩
  · rfl
  · exact (h.disjoint h₁ h₂).elim
  · exact (h.disjoint h₂ h₁).elim
  · rfl

#print axioms tileRec.unique

end Lachesis
