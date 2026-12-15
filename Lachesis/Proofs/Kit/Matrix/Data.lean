import Model.Model

/-! # Weak payload accesses

The read side is defined as soon as the execution supplies numbers for its
operands. A store or a copy needs no hypothesis about its value.
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {e j x : E}
  {t : I.Th} {r : I.Rec} {k n : Nat} {fp : List I.Loc} {v : Val} {o : AsyncOperand}

def Data (G : Exec I E) (e : E) : Prop :=
  G.obj e = false ∧ ¬G.strong e ∧ ∀ op ∈ G.acc? e, (G.Reads e → ∃ n, G.rv e = .num n) → op.2.defined

theorem Data.read (h : G.ev e = .own t r k (.acc ⟨fp,.read .weak .ret v⟩)) : G.Data e := by
  simp [Data,obj,strong,acc?,scope?,Reads,rv,h,Op.mapR,Op.obj,Op.scope?,Op.rv?,Op.reads,Op.defined]
  rintro n rfl
  rfl

theorem Data.write (h : G.ev e = .own t r k (.acc ⟨fp,.write .weak n⟩)) : G.Data e := by
  simp [Data,obj,strong,acc?,scope?,h,Op.mapR,Op.obj,Op.scope?,Op.defined]

theorem Data.unit_read (h : G.ev e = .unit j ⟨fp,.read .weak (.feed o) v⟩) : G.Data e := by
  simp [Data,obj,strong,acc?,scope?,Reads,rv,h,Op.obj,Op.scope?,Op.rv?,Op.reads,Op.defined]
  rintro n rfl
  rfl

theorem Data.unit_write (h : G.ev e = .unit j ⟨fp,.write .weak n⟩) : G.Data e := by
  simp [Data,obj,strong,acc?,scope?,h,Op.obj,Op.scope?,Op.defined]

theorem Data.copy (h : G.ev e = .unit j ⟨fp,.copy x⟩) : G.Data e := by
  simp [Data,obj,strong,acc?,scope?,h,Op.obj,Op.scope?,Op.defined]

end Lachesis.Exec
