import Proofs.Kit.AluTotal
import Proofs.Kit.Deterministic
import Std.Data.HashMap.Lemmas

/-!
# Symbolic register values between cuts of an instruction stream

A bank distinguishes absent registers, registers holding an arbitrary word, and registers whose value has a term. This keeps existence of a valid next step separate from the values needed to place events. Only computations with a unique result build terms. Constant folding uses the model, including its test for unspecified results. A caller may reduce terms further by any proved identities at the current cut.
-/

namespace Lachesis.Flow

inductive Term
  | lit (n : Nat)
  | var (i : Nat)
  | unary (o : AluOp) (x : Term)
  | binary (o : AluOp) (x y : Term)
  | ternary (o : AluOp) (x y z : Term)
  | part (x : Term) (lo w : Nat)
  | disp (x : Term) (w : Nat) (k : Int)
  deriving DecidableEq, Repr

abbrev Valuation := Nat → Nat

def Term.eval (ρ : Valuation) : Term → Nat
  | .lit n => n
  | .var i => ρ i
  | .unary o x => o.apply [x.eval ρ]
  | .binary o x y => o.apply [x.eval ρ,y.eval ρ]
  | .ternary o x y z => o.apply [x.eval ρ,y.eval ρ,z.eval ρ]
  | .part x lo w => bits (x.eval ρ) lo w
  | .disp x w k => ofInt w (x.eval ρ + k)

def Term.nat? : Term → Option Nat
  | .lit n => some n
  | _ => none

abbrev Value := Option Term

def Fits (ρ : Valuation) (v : Value) (n : Nat) : Prop := ∀ t ∈ v, t.eval ρ = n

@[simp] theorem fits_unknown (ρ : Valuation) (n : Nat) : Fits ρ none n := by simp [Fits]

@[simp] theorem fits_term {ρ : Valuation} {t : Term} {n : Nat} : Fits ρ (some t) n ↔ t.eval ρ = n := by
  simp [Fits]

/-- Reduce only on concrete operands or on a caller's justified equality. A symbolic computation of more than three inputs can safely give up its value. -/
def compute (reduce : Term → Term) (o : AluOp) (xs : List Value) : Value := do
  let ts ← xs.mapM id
  match ts.mapM Term.nat? with
  | some ns =>
    guard (o.unspec ns).isNone
    return .lit (o.apply ns)
  | none =>
    guard (detOp o)
    match ts with
    | [x] => return reduce (.unary o x)
    | [x,y] => return reduce (.binary o x y)
    | [x,y,z] => return reduce (.ternary o x y z)
    | _ => none

def part (reduce : Term → Term) (v : Value) (lo w : Nat) : Value :=
  v.map fun t => match t with
    | .lit n => .lit (bits n lo w)
    | t => reduce (.part t lo w)

def disp (reduce : Term → Term) (v : Value) (w : Nat) (k : Int) : Value :=
  v.map fun t => match t with
    | .lit n => .lit (ofInt w (n + k))
    | t => reduce (.disp t w k)

def Sound (ρ : Valuation) (reduce : Term → Term) : Prop := ∀ t, (reduce t).eval ρ = t.eval ρ

variable {ρ : Valuation} {reduce : Term → Term} {n : Nat} {xs : List Value} {ns : List Nat} {ts : List Term}

theorem part_fits (hs : Sound ρ reduce) {v : Value} (h : Fits ρ v n) (lo w : Nat) :
    Fits ρ (part reduce v lo w) (bits n lo w) := by
  cases v with
  | none => exact fits_unknown _ _
  | some t =>
    rw [fits_term] at h
    subst n
    cases t <;> simp [part, hs _, Term.eval]

theorem disp_fits (hs : Sound ρ reduce) {v : Value} (h : Fits ρ v n) (w : Nat) (k : Int) :
    Fits ρ (disp reduce v w k) (ofInt w (n+k)) := by
  cases v with
  | none => exact fits_unknown _ _
  | some t =>
    rw [fits_term] at h
    subst n
    cases t <;> simp [disp, hs _, Term.eval]

theorem values_eq (h : List.Forall₂ (Fits ρ) xs ns) (he : xs.mapM id = some ts) :
    ns = ts.map (Term.eval ρ) := by
  induction h generalizing ts with
  | nil => cases he; rfl
  | @cons v x vs ys h _ ih =>
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨t, rfl, ts, ht, rfl⟩ := he
    rw [fits_term] at h
    rw [List.map_cons, h, ih ht]

private theorem lit_eq (ρ : Valuation) (he : ts.mapM Term.nat? = some ns) : ns = ts.map (Term.eval ρ) := by
  induction ts generalizing ns with
  | nil => cases he; rfl
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨x, hx, ys, hy, rfl⟩ := he
    have ht : t.eval ρ = x := by cases t <;> simp_all only [Term.nat?, Term.eval, Option.some.injEq, reduceCtorEq]
    rw [List.map_cons, ht, ih hy]

theorem calc_fits (hs : Sound ρ reduce) {o : AluOp} (h : List.Forall₂ (Fits ρ) xs ns) (hg : o.gives ns n) :
    Fits ρ (compute reduce o xs) n := by
  cases he : xs.mapM id with
  | none => simp [compute, he]
  | some ts =>
    obtain rfl := values_eq h he
    simp only [compute, he, Option.bind_eq_bind, Option.bind_some]
    cases hc : ts.mapM Term.nat? with
    | some zs =>
      obtain rfl := lit_eq ρ hc
      cases hu : o.unspec (ts.map (Term.eval ρ)) <;> simp [AluOp.gives, hu, guard, Term.eval] at hg ⊢
      exact hg.symm
    | none =>
      by_cases ho : detOp o
      · have hu := detOp_unspec ho (ts.map (Term.eval ρ))
        simp [AluOp.gives, hu] at hg
        subst n
        rcases ts with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | zs⟩⟩⟩ <;>
          simp [guard, ho, hs _, Term.eval]
      · simp [guard, ho]

end Lachesis.Flow
