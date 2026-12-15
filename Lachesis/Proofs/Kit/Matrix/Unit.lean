import Proofs.Kit.Events

/-!
# Access operands under the naming of unit events

The map from events to names changes only references. A read or write has none.
-/

namespace Lachesis

variable {E A B L : Type} {a : Access L E .unit} {g : E → B} {fp : List L}

theorem Access.mapR_read {s : Strength Rd} {o : Use .unit} {v : Val}
    (h : (⟨a.fp, a.op.mapR g⟩ : Access L B .unit) = ⟨fp, .read s o v⟩) : a = ⟨fp, .read s o v⟩ := by
  obtain ⟨p,u⟩ := a
  cases u <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem Access.mapR_write {s : Strength Wr} {n : Nat}
    (h : (⟨a.fp, a.op.mapR g⟩ : Access L B .unit) = ⟨fp, .write s n⟩) : a = ⟨fp, .write s n⟩ := by
  obtain ⟨p,u⟩ := a
  cases u <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

variable {Th Cta Clu R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {t : Th} {i j u : Nat} {r : StepOut L} {x : Ev L}

theorem Prog.Executes.unit_write (h : P.Executes runs G) {s : Strength Wr} {n : Nat}
    (hr : (runs t)[i]? = some r) (hb : (r.unit[u]?).bind (·[j]?) = some ⟨fp,.write s n⟩)
    (hi : ownAt runs t i 0 u = some x) :
    ∃ e q, G.ev e = .unit q ⟨fp,.write s n⟩ ∧ G.ev q = .own t (t,i) 0 x := by
  obtain ⟨e,q,a,he,hq,_,ha⟩ := h.unit_event hr hb hi
  rw [Access.mapR_write ha] at he
  exact ⟨_,_,he,hq⟩

end Lachesis
