import Proofs.FA4.Output.Paths
import Proofs.FA4.Flow.Checked

/-! # The path certificate with load coordinates

Reuse the safety certificate at every thread where the extra inspection
is trivial. Only the loader warp needs a new check. Both certificates
use `Cut.Checked` itself, including its choice of finite frames.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Cut

private theorem strengthen {α : Type} {o : Option α} {n : Nat} {p q : α → Nat → Bool}
    (extra : Nat → Bool)
    (h : o.map (fun a => (List.range n).all (p a)) = some true)
    (same : ∀ a t, extra t = false → p a t = q a t)
    (added : o.map (fun a => (List.range n).all fun t => !extra t || q a t) = some true) :
    o.map (fun a => (List.range n).all (q a)) = some true := by
  cases o with
  | none => contradiction
  | some a =>
    simp only [Option.map_some,Option.some.injEq,List.all_eq_true] at h added ⊢
    intro t ht
    cases he : extra t
    · rw [← same a t he]
      exact h t ht
    · simpa only [he,Bool.not_true,Bool.false_or] using added t ht

private def decoded := (decodeKernelText text).toOption.map fun d => (d,census d.body.toArray)

private theorem accepted_inputs :
    decoded.map (fun p => Checked (inspectInputs p.2) p.1) = some true := by
  have h : decoded.map (fun p => Checked (inspectAll p.2) p.1) = some true := by
    have ha := Cut.accepted
    unfold Cut.accepts at ha
    simp only [decoded,Option.map_map,Function.comp_def]
    exact ha
  unfold Checked at h ⊢
  refine strengthen (fun t => t/32 == 14) h ?_ ?_
  · intro a t ht
    have hn : ¬ t / 32 = 14 := by simpa using ht
    simp only [inspectInputs,loadCheck,ite_eq_right hn,Bool.and_true]
  · native_decide

theorem checked_inputs {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Checked (inspectInputs (census d.body.toArray)) d := by
  have h := accepted_inputs
  rw [decoded,hd] at h
  exact Option.some.inj h

#print axioms checked_inputs

end Lachesis.FA4.Out
