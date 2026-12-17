import Proofs.Kit.Realizable.SingleWrites

/-!
# Write footprints and reserved locations of a valid step

Each thread event accesses ordinary data or a single resource word.
A meeting word must be for the current instance. The same facts cover
both a completed rendezvous and a failed one leaving just the offer.
-/

namespace Lachesis.Realizable

open Front Single

namespace ProperRecord

variable {slot : Loc} {x : Ev Loc} {r : StepOut Loc}

/-- A thread event is an ordinary action or names one resource word. -/
def Own (slot : Loc) (x : Ev Loc) : Prop :=
  Action x ∨ ∃ l, x.fp = [l] ∧ ∀ c q n, Loc.meet c q n = l → Loc.meet c q n = slot

theorem Own.proper {a : Access Loc Empty .thread} (h : Own slot (.acc a)) : Proper a := by
  rcases h with h | ⟨l,hf,_⟩
  · exact h.2
  · intro _
    change a.fp = [l] at hf
    rw [hf]
    exact List.nodup_singleton l

theorem Own.meet (h : Own slot x) (c q n) (hl : Loc.meet c q n ∈ x.fp) :
    Loc.meet c q n = slot := by
  rcases h with h | ⟨l,hf,hw⟩
  · obtain ⟨_,hd⟩ := h.data _ hl
    exact hd.not_meet.elim
  · rw [hf] at hl
    exact hw c q n (List.mem_singleton.mp hl)

theorem of_own {xs : List (List (Ev Loc))} (h : ∀ x ∈ xs.flatten, Own slot x) :
    Writes (Own slot) ⟨xs,[]⟩ := ⟨h,by simp⟩

theorem independent (h : Writes Action r) : Writes (Own slot) r :=
  ⟨fun x hx => .inl (h.actions x hx),h.work⟩

theorem point {l : Loc} (hf : x.fp = [l]) (hl : ∀ c q n, Loc.meet c q n = l → Loc.meet c q n = slot) :
    Own slot x := .inr ⟨l,hf,hl⟩

theorem access {a : Access Loc Empty .thread} {w : Win}
    (hd : ∀ l ∈ a.fp, Layout.Data w l)
    (hp : Proper a) : Own slot (.acc a) :=
  .inl ⟨⟨w,hd⟩,hp⟩

variable {env : Env Reg Loc} {s z : TState Reg} {i : Instr Reg} {a : Nat} {m : Meet}

private theorem sync {ord} :
    ∀ x ∈ (syncEvs env s a ord m).flatten, Own (env.meet s.meets) x := by
  intro x hx
  simp [syncEvs] at hx
  rcases hx with rfl|rfl|rfl <;> exact point rfl (fun _ _ _ e => e)

theorem met {ord ys z' ok} (he : meetStep env s i a ord m ys z' ok = some (r,z))
    (hy : ∀ x ∈ ys.flatten, Own (env.meet s.meets) x) : Writes (Own (env.meet s.meets)) r :=
  ⟨meetStep_own he sync hy, by simp [meetStep_unit he]⟩

theorem tc {after rest} (he : tcStep env s i a m rest after = some (r,z))
    (hr : ∀ xs, rest () = some xs → ∀ x ∈ xs.flatten, Own (env.meet s.meets) x)
    (ha : ∀ x ∈ after.flatten, Own (env.meet s.meets) x) : Writes (Own (env.meet s.meets)) r :=
  ⟨tcStep_own he sync hr ha, by simp [tcStep_unit he]⟩

theorem issued {iss bs s'} (he : tcIssue env s i a m iss bs s' = some (r,z))
    (hw : Work bs) : Writes (Own (env.meet s.meets)) r := by
  obtain ⟨own, unit⟩ := tcIssue_events he sync (.inl trivial)
  exact ⟨own, by simpa [unit] using hw⟩

end ProperRecord

end Lachesis.Realizable
