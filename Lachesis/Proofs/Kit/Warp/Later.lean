import Proofs.Kit.Warp.Lanes
import Proofs.Kit.Ordinary

/-!
# Warp meetings past a failed line (D-UB)

A lane numbers its warp meetings by its count (`TState.meets`, `Env.meet`). A step's meetings are at the count and the
count after it counts them, a failed meeting once passed (`TState.clearFault`, `fault_meets`); passing a failed line
(`Prog.Past`) keeps the count. So a lane's runs meet below its count where it stopped, and the effects it issues later
at that count or above (`issued_meets`). The stuck lane with the lowest count therefore meets, in its run, only records
of the other lanes' runs (`Stuck.prefix_meetings`): its ordinary proof reads no later effect at its meetings.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front Lachesis.Prog

variable {L : Type} {env : Env Reg L}

/-- A record of a list has its meetings in the list's. -/
theorem meetIn_of_mem {l : L} {o : Offer} {ins : Offers} :
    ∀ {rs : List (StepOut L)} {r : StepOut L}, r ∈ rs → MeetR r l o ins → MeetIn rs l o ins
  | _ :: _, _, .head _, h => .inl h
  | _ :: _, _, .tail _ hm, h => .inr (meetIn_of_mem hm h)

variable [DecidableEq L]

/-- **A step's meetings are at the lane's count**, and the count after it, a failed meeting counted, is past them. -/
theorem valid_meets {s s' : TState Reg} {r : StepOut L} (hv : Valid env s r s') :
    s.meets ≤ s'.meets + s'.fault.toNat ∧
      ∀ l o ins, MeetR r l o ins → l = env.meet s.meets ∧ s.meets < s'.meets + s'.fault.toNat := by
  obtain ⟨-, g, i, -, hF⟩ := stepFacts hv
  cases hf : s'.fault
  · have hm := hF.meets hf
    refine ⟨by rw [hm]; simp, fun l o ins h => ⟨(hF.meet l o ins h).2.2.1, ?_⟩⟩
    obtain ⟨hmask, hg, -⟩ := hF.meet l o ins h
    simp [hm, hg, hmask]
  · have hk := fault_meets hv hf
    exact ⟨by simp [hk], fun l o ins h => ⟨(hF.meet l o ins h).2.2.1, by simp [hk]⟩⟩

/-- **Meetings past failed lines are at later counts**: along steps and passed failed lines (`Prog.Later`'s), the
count, a failed meeting counted, never falls, and each meeting lies between the first state's count and the last's. -/
theorem later_meets : ∀ {rs : List (StepOut L)} {a z : TState Reg},
    RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) a rs z →
      a.meets + a.fault.toNat ≤ z.meets + z.fault.toNat ∧ ∀ l o ins, MeetIn rs l o ins →
        ∃ m, a.meets + a.fault.toNat ≤ m ∧ m < z.meets + z.fault.toNat ∧ l = env.meet m
  | [], a, z, h => by cases h; exact ⟨le_rfl, fun _ _ _ h => h.elim⟩
  | r :: rs, a, z, ⟨b, hv, h⟩ => by
    obtain ⟨hle, hin⟩ := later_meets h
    rcases hv with hv | ⟨-, rfl, hp⟩
    · have hf : a.fault = false := (stepFacts hv).1
      obtain ⟨h1, h2⟩ := valid_meets hv
      refine ⟨by simp only [hf, Bool.toNat_false]; omega, fun l o ins hm => ?_⟩
      rcases hm with hm | hm
      · obtain ⟨rfl, hlt⟩ := h2 l o ins hm
        exact ⟨a.meets, by simp [hf], by omega, rfl⟩
      · obtain ⟨m, hm1, hm2, rfl⟩ := hin l o ins hm
        exact ⟨m, by simp only [hf, Bool.toNat_false]; omega, hm2, rfl⟩
    · have he : b.meets + b.fault.toNat = a.meets + a.fault.toNat := by rw [hp.1]; simp [TState.clearFault]
      refine ⟨by omega, fun l o ins hm => ?_⟩
      rcases hm with ⟨_, _, hm⟩ | hm
      · simp at hm
      · obtain ⟨m, hm1, hm2, rfl⟩ := hin l o ins hm
        exact ⟨m, by omega, hm2, rfl⟩

/-- **A lane's issued records** (`Prog.Undefined`): its run meets below its count where it stopped, a failed meeting
counted, and its later effects at that count or above. -/
theorem issued_meets {pre tail : List (StepOut L)} {s : TState Reg} (hr : Run env env.start pre s)
    (ht : Later env s tail) :
    (∀ l o ins, MeetIn pre l o ins → ∃ m < s.meets + s.fault.toNat, l = env.meet m) ∧
      ∀ l o ins, MeetIn tail l o ins → ∃ m, s.meets + s.fault.toNat ≤ m ∧ l = env.meet m := by
  refine ⟨fun l o ins h => ?_, fun l o ins h => ?_⟩
  · obtain ⟨m, -, h2, h3⟩ := (later_meets hr.later).2 l o ins h
    exact ⟨m, h2, h3⟩
  · obtain ⟨_, g⟩ := ht
    obtain ⟨m, h1, -, h3⟩ := (later_meets g).2 l o ins h
    exact ⟨m, h1, h3⟩

variable {Th Cta Clu : Type} {P : Prog Th Cta Clu L Reg}

/-- **The lowest stuck lane meets only runs**: where some run is stuck and the records issued extend the runs
(`Prog.Undefined`), a stuck lane of the lowest count, a failed meeting counted, meets in its run no record past another
lane's run, as long as one instance word is one count (`hmeet`, as a launch's `Env.meet`). -/
theorem _root_.Lachesis.Prog.Stuck.prefix_meetings {pre rs : Th → List (StepOut L)} (hst : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧
      (tail = [] ∨ NoStep (P.env t) s ∧ Later (P.env t) s tail))
    (hmeet : ∀ t u m m', (P.env t).meet m = (P.env u).meet m' → m = m') :
    ∃ t s, Run (P.env t) (P.env t).start (pre t) s ∧ NoStep (P.env t) s ∧
      ∀ i k j l x ins, ownAt pre t i k j = some (.meet l x ins) →
        ∀ u i' k' j' y ins', ownAt rs u i' k' j' = some (.meet l y ins') → i' < (pre u).length := by
  classical
  have hex : ∃ n t s, Run (P.env t) (P.env t).start (pre t) s ∧ NoStep (P.env t) s ∧
      s.meets + s.fault.toNat = n := by
    obtain ⟨t, s, hr, hn⟩ := hst
    exact ⟨_, t, s, hr, hn, rfl⟩
  obtain ⟨t, s, hr, hn, hc⟩ := Nat.find_spec hex
  refine ⟨t, s, hr, hn, fun i k j l x ins h u i' k' j' y ins' h' => ?_⟩
  obtain ⟨r, hr', hk⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, rfl⟩ := (issued_meets (tail := []) hr ⟨s, rfl⟩).1 l x ins
    (meetIn_of_mem (List.mem_of_getElem? hr') ⟨k, j, hk⟩)
  refine Nat.lt_of_not_le fun hge => ?_
  obtain ⟨su, tail, hru, he, ht⟩ := hb u
  obtain ⟨r', hr'', hk'⟩ := Option.bind_eq_some_iff.1 h'
  rw [he, List.getElem?_append_right hge] at hr''
  rcases ht with rfl | ⟨hnu, hlu⟩
  · simp at hr''
  obtain ⟨m', hm', heq⟩ := (issued_meets hru hlu).2 _ y ins'
    (meetIn_of_mem (List.mem_of_getElem? hr'') ⟨k', j', hk'⟩)
  have hmin := Nat.find_min' hex ⟨u, su, hru, hnu, rfl⟩
  have := hmeet t u m m' heq
  omega

#print axioms Lachesis.Prog.Stuck.prefix_meetings

end Lachesis.Warp
