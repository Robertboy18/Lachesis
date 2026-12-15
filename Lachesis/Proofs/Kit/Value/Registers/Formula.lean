import Proofs.Kit.Value.Registers

/-! # A deterministic register expression at a cut

Interpret the leaves at the start of the segment in the checked bank.
Flow's own computation and fitting rules decide which terms survive.
-/

namespace Lachesis.Flow.Origin

def formula (b : Bank) : Origin → Value
  | .source 0 (.reg d) => b[d]?.join
  | .source _ (.imm n) => some (.lit n)
  | .alu op xs => compute id op (xs.map (formula b))
  | .part p lo w => Flow.part id (formula b p) lo w
  | _ => none

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base n : Nat} {p : Origin} {ρ : Valuation} {b : Bank}

theorem Gives.fits (h : Gives x base p n) (hb : Holds ρ b (x.st base)) :
    Fits ρ (formula b p) n := by
  induction p using Origin.rec
    (motive_2 := fun ps => ∀ ns, List.Forall₂ (Gives x base) ps ns →
      List.Forall₂ (Fits ρ) (ps.map (formula b)) ns) generalizing n
  case source i a =>
    rw [gives_source] at h
    cases i <;> cases a <;> simp only [formula,fits_unknown]
    · rename_i d
      cases he : b[d]? with
      | none => exact fits_unknown _ _
      | some v =>
        obtain ⟨m,hm,hf⟩ := hb he
        exact (Option.some.inj (hm.symm.trans h)) ▸ hf
    all_goals rw [fits_term,Term.eval]; exact Option.some.inj h
  case alu op ps ih =>
    obtain ⟨_,hs,hg⟩ := gives_alu.mp h
    rw [formula]
    exact calc_fits (fun _ => rfl) (ih _ hs) hg
  case part p lo w ih =>
    obtain ⟨_,hp,rfl⟩ := gives_part.mp h
    rw [formula]
    exact part_fits (fun _ => rfl) (ih hp) lo w
  case nil _ hs =>
    cases hs; exact .nil
  case cons _ _ ih it _ hs =>
    cases hs with
    | cons hp hs => exact .cons (ih hp) (it _ hs)
  all_goals simp only [formula,fits_unknown]

/-- An address can also use the displacement mode, which takes its
register from the input table of the instruction. -/
def operand (b : Bank) (t : Table) (i : Nat) : Src Nat → Value
  | .disp d w k => disp id (formula b (read t i (.reg d))) w k
  | a => formula b (read t i a)

theorem Tracked.operand {t : Table} {i : Nat} {a : Src Nat}
    (h : Tracked x base t (x.st (base+i))) (hb : Holds ρ b (x.st base))
    (ha : (x.st (base+i)).val e a = some n) :
    Fits ρ (Origin.operand b t i a) n := by
  cases a with
  | disp d w k =>
    cases hr : (x.st (base+i)).regs d with
    | none => simp [TState.val,hr] at ha
    | some v =>
      simp [TState.val,hr] at ha
      rw [← ha]
      exact disp_fits (fun _ => rfl) ((h (d := d) hr).fits hb) w k
  | reg d => exact (h (d := d) ha).fits hb
  | imm n => simpa [Origin.operand,read,formula,Term.eval,TState.val] using ha
  | shared _ => simp [Origin.operand,read,formula]

#print axioms Tracked.operand
#print axioms Gives.fits

end Lachesis.Flow.Origin
