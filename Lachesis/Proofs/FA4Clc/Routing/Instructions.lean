import Proofs.FA4Clc.Routing.Trajectory
import Proofs.FA4.Protocol.Points

/-!
# Directions seen at a decoded instruction

Whether a contact is an acquire or a contribution depends only on the
reported instruction and its guard. The barrier address, count and
phase are all supplied separately by the checked schedule.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox
open FA4 (Thread)

def direction : Pulse → Direction
  | .wait .. => .wait
  | _ => .send

def directions (i : Instr Nat) : List Direction :=
  if ((uses i).bind Uses.report).isSome then
    match i with
    | .mbInit .. => []
    | .waitLoop .. => [.wait]
    | .bar _ _ .sync => [.send,.wait]
    | _ => [.send]
  else []

section Step

variable {L : Type} {e : Env Nat L} {s : State} {inp : Inputs}
  {ps : List Pulse} {i : Instr Nat}

private theorem assigned (obs : reports e inp s i = some ps) :
    (signals ps).map direction = directions i := by
  obtain ⟨u,found,read⟩ := Option.bind_eq_some_iff.mp obs
  by_cases silent : u.report = none
  · simp only [Uses.observe,silent,Option.some.injEq] at read
    subst ps
    simp [directions,found,silent,signals]
  revert obs
  apply cases_report found silent (goal := fun i => reports e inp s i = some ps →
    (signals ps).map direction = directions i)
  · intro a mb ho
    simp only [reports,uses,Option.bind_some,Uses.observe,onAddress] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨_,_,rfl⟩ := Warp.mapM_one hns
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [signals,direction,directions,uses,onAddress]
  · rintro d a k m tx (rfl|rfl) ho <;>
      simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
        Uses.observe,arrival,onAddress] at ho
    all_goals
      obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨_,_,_,_,_,_,rfl⟩ := Warp.mapM_three hns
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨⟨⟩,_,rfl⟩ := h
      simp [signals,direction,directions,uses,port,arrival,onAddress]
  · intro a n ho
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Uses.observe,onAddress] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨_,_,_,_,rfl⟩ := Warp.mapM_two hns
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [signals,directions,uses,port,onAddress]
  · intro d a q hint ho
    simp only [reports,uses,port,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Uses.observe,onAddress] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨_,_,_,_,rfl⟩ := Warp.mapM_two hns
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨⟨⟩,_,⟨⟩,_,rfl⟩ := h
    simp [signals,direction,directions,uses,port,onAddress]
  · intro b n w ho
    cases w <;> simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.bind_none,
      Option.pure_def,Uses.observe] at ho
    all_goals try contradiction
    all_goals
      obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨_,_,_,_,rfl⟩ := Warp.mapM_two hns
      cases h
      simp [signals,direction,directions,uses,port]
  · intro a ho
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Uses.observe,onAddress] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨_,_,rfl⟩ := Warp.mapM_one hns
    obtain ⟨⟨⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [signals,direction,directions,uses,port,onAddress]
  · intro d a cs mb ho
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Uses.observe,onAddress,List.getElem?_cons_succ,List.getElem?_cons_zero] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨_,_,_,_,rfl⟩ := Warp.mapM_two hns
    obtain ⟨⟨⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [signals,direction,directions,uses,port,onAddress]

end Step

/-- All guarded choices of a synchronization site have been made
by the time the instruction is reached. -/
private theorem guards :
    (decodeKernelText text).toOption.map (fun d => d.body.all fun (g,i) =>
      (directions i).isEmpty || g.isNone) = some true := by
  native_decide

theorem at_step {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
    {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
    {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
    {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}
    {t : Thread ℓ} {n : Nat} {i : Instr Nat} {mask : Guard Nat}
    (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (hd : decodeKernelText text = .ok d)
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (hit : n < (runs t).length)
    (atPC : d.body[((tape t).st n).pc]? = some (mask,i)) (y : Direction) :
    (∃ p, (n,p) ∈ actual tape win t ∧ direction p = y) ↔ y ∈ directions i := by
  obtain ⟨_,_,_,_,_,follow,_⟩ := path
  obtain ⟨_,seg,_⟩ := follow.seen t (Nat.zero_le _)
  simp only [untilLive,live t,Bool.false_eq_true,ite_false] at seg
  obtain ⟨ps,obs⟩ := seg.nth (Nat.zero_le _) hit
  have mem (p : Pulse) : (n,p) ∈ actual tape win t ↔ p ∈ signals ps := by
    simp [actual,contacts,List.mem_range',hit,obs]
  simp only [mem]
  suffices eq : (signals ps).map direction = directions i by
    rw [← eq,List.mem_map]
  have pass := List.all_eq_true.mp (FA4.of_decode guards hd) _ (List.mem_of_getElem? atPC)
  change ((directions i).isEmpty || mask.isNone) = true at pass
  change ((ℓ.prog d).env t).code[((tape t).st n).pc]? = some (mask,i) at atPC
  simp only [observe,atPC,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at obs
  obtain ⟨on,enabled,obs⟩ := obs
  cases on with
  | false =>
    cases obs
    cases mask with
    | none => simp [Guard.eval] at enabled
    | some _ => simpa [signals] using (show directions i = [] by simpa using pass).symm
  | true =>
    obtain ⟨u,hu,obs⟩ := Option.bind_eq_some_iff.mp obs
    exact assigned (e := (ℓ.prog d).env t) (s := (tape t).st n)
      (inp := (description.crew.memberAt (ℓ := ℓ) win t).inp)
      (Option.bind_eq_some_iff.mpr ⟨u,hu,Option.eq_some_of_filter_eq_some obs⟩)

end Lachesis.FA4Clc.Proof.Routing
