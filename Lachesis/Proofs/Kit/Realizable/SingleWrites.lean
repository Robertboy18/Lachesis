import Proofs.Exist.Fit
import Proofs.Kit.Realizable.Front.LayoutLookup

/-!
# Footprints of independent instructions

The same reasoning applies to the old records and to the step with
rechosen inputs. A read can repeat a location, a write cannot.
-/

namespace Lachesis.Realizable.Single

open Front

def Proper {R : Type} {p : Perf} (a : Access Loc R p) : Prop :=
  a.op.writes → a.fp.Nodup

def DataFp (ls : List Loc) : Prop := ∃ w, ∀ l ∈ ls, Layout.Data w l

def Action : Ev Loc → Prop
  | .acc a => DataFp a.fp ∧ Proper a
  | .meet .. => False
  | _ => True

def Work (bs : List (Access Loc Nat .unit)) : Prop :=
  ∀ b ∈ bs, DataFp b.fp ∧ Proper b

/-- Independent and meeting records need different facts about thread
events. Their issued work satisfies the same footprint conditions. -/
structure Writes (P : Ev Loc → Prop) (r : StepOut Loc) : Prop where
  actions : ∀ x ∈ r.own.flatten, P x
  work : ∀ bs ∈ r.unit, Work bs

theorem Action.data {x : Ev Loc} (h : Action x) (l) (hl : l ∈ x.fp) : ∃ w, Layout.Data w l := by
  cases x <;> simp only [Ev.fp, List.not_mem_nil] at hl
  · obtain ⟨w,hw⟩ := h.1
    exact ⟨w,hw l hl⟩
  · exact False.elim h

theorem fixed {op : Op Empty .thread} {ls : List Loc} {w : Win} {k : Nat}
    (hp : ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Layout.Data w l) : Action (.acc ⟨ls,op⟩) :=
  ⟨⟨w,hp.2.2⟩, fun _ => hp.1⟩

theorem subcopy {ps : List (Option Nat × Nat)} :
    (ps.partition (·.1.isSome)).1.Sublist ps ∧ (ps.partition (·.1.isSome)).2.Sublist ps := by
  rw [List.partition_eq_filter_filter]
  exact ⟨List.filter_sublist, List.filter_sublist⟩

theorem unitOf {us : List (List (Access Loc Nat .unit))} {i : AsyncOp}
    (h : ∀ bs ∈ us, Work bs) : Writes Action ⟨[us.map fun _ => .issue i],us⟩ :=
  ⟨by simp [Action],h⟩

theorem silent : Writes Action ⟨[],[]⟩ := ⟨by simp,by simp⟩

end Lachesis.Realizable.Single
