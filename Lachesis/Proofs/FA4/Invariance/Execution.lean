import Proofs.FA4.Coverage

/-!
# Approximation choices in a complete FA4 run

An approximate instruction leaves its result in a register. Its event
record omits that word. Keep the exiting register states and require
one function of decoded PC and input words across all visits, threads
and launches in the comparison.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front

/-- The choice of an active approximate instruction at one state transition. -/
def ApproxStep (φ : Nat → List Nat → Nat) (e : Env Reg Loc) (s z : TState Reg) : Prop :=
  ∀ g op ftz dst srcs, e.code[s.pc]? = some (g, .approx op ftz dst srcs) →
    g.eval e s = some true → ∀ vs, srcs.mapM (s.val e) = some vs →
      z.regs dst = some (φ s.pc vs)

/-- Wherever PTX allows some result for these source words at an
approximate site, `φ` returns an allowed one. -/
def Legal (d : KDecoded) (φ : Nat → List Nat → Nat) : Prop :=
  ∀ pc vs g op ftz dst srcs, d.body[pc]? = some (g,.approx op ftz dst srcs) →
    ∀ y, Float.Holds op ftz vs y → Float.Holds op ftz vs (φ pc vs)

/-- Every executed approximate instruction returns the word fixed at its
site for these source bits. The tape already checks PTX's error bound. -/
def FixedApprox {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {t : Thread ℓ} (φ : Nat → List Nat → Nat) (x : ThreadTape d runs t) : Prop :=
  ∀ i < (runs t).length, ApproxStep φ ((ℓ.prog d).env t) (x.st i) (x.st (i+1))

/-- In addition to a complete execution, require witnesses to the assumed
approximation choices on the very runs that generate its events. -/
def RunsWith (φ : Nat → List Nat → Nat) (ℓ : KLaunch) (d : KDecoded)
    {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∃ runs, (ℓ.prog d).Runs runs ∧ (ℓ.prog d).Executes runs X ∧
    ∀ t, ∃ x : ThreadTape d runs t,
      Exited ((ℓ.prog d).env t) (x.st (runs t).length) ∧ FixedApprox φ x

theorem RunsWith.complete {φ : Nat → List Nat → Nat} {ℓ : KLaunch} {d : KDecoded}
    {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} (h : RunsWith φ ℓ d X) :
    CompleteExecution ℓ d X := by
  obtain ⟨r,hr,he,ht⟩ := h
  refine ⟨r,hr,fun t => ?_,he⟩
  obtain ⟨x,hx,-⟩ := ht t
  exact ⟨_,x.last_run,.inl hx⟩

open Cut

/-- Build the safety profile from the approximation witnesses. This keeps
the register choices attached to the same execution throughout. -/
theorem RunsWith.history {φ : Nat → List Nat → Nat} {ℓ : KLaunch} {d : KDecoded}
    {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} (h : RunsWith φ ℓ d X)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (ha : X.Admitted) :
    ∃ (runs : Thread ℓ → List (StepOut Loc)) (f : Profile ℓ runs), History d f X ∧
      ∀ t, ∃ (x : ThreadTape d runs t) (rs : List Cut.Row),
        Page (inspectAll (census d.body.toArray)) f x rs ∧ FixedApprox φ x := by
  obtain ⟨r,hr,he,ht⟩ := h
  choose x hx using ht
  obtain ⟨f,H,pages⟩ := history_on hd hc ha hr he x (fun t => (hx t).1)
  refine ⟨r,f,H,fun t => ?_⟩
  obtain ⟨rs,p⟩ := pages t
  exact ⟨x t,rs,p,(hx t).2⟩

#print axioms RunsWith.history

end Lachesis.FA4.Out
