import Proofs.FA4.Protocol.Projection
import Proofs.FA4.Protocol.Words

/-! # Footprints of protocol instructions, including the rendezvous prefix -/

namespace Lachesis.FA4.Cut

open Lachesis.Flow Lachesis.Front

def SyncWord (l : Loc) : Prop := ¬OffWord l ∨ ∃ c w m, l = .meet c w m

def SyncOnly (r : StepOut Loc) : Prop :=
  (∀ s ∈ r.own, ∀ e ∈ s, (∀ l ∈ e.fp, SyncWord l) ∧ (∀ a, e = .acc a → a.fp ≠ [])) ∧
  (∀ u ∈ r.unit, ∀ a ∈ u, (∀ l ∈ a.fp, SyncWord l) ∧ a.fp ≠ [])

private theorem rendezvous_footprint {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v : State}
    {x : Nat} {mt : Meet} {rest : List (List (Ev Loc))} (hrest : SyncOnly ⟨rest, []⟩) :
    SyncOnly ⟨syncEvs ((ℓ.prog d).env t) v x false mt ++ rest, []⟩ := by
  have hm : ((ℓ.prog d).env t).meet v.meets = .meet t.1 (t.2.val / 32) v.meets := rfl
  have hprefix : SyncOnly ⟨syncEvs ((ℓ.prog d).env t) v x false mt, []⟩ := by
    simp [SyncOnly, syncEvs, meetEv, hm, Ev.fp, SyncWord]
  simpa only [SyncOnly, List.forall_mem_append] using ⟨⟨hprefix.1, hrest.1⟩, hrest.2⟩

private theorem mbar_footprint {c b : Nat} (hw : (Word.mb b).Valid) :
    (∀ l ∈ mbFp c b, SyncWord l) ∧ mbFp c b ≠ [] := by
  exact ⟨fun _ hl => .inl (Word.protected_loc hw hl), by simp [mbFp]⟩

private theorem seen_bar {e : Env Nat Loc} {v : State} {w : Bool} {xs : List Nat}
    (h : Seen e v (some ⟨.bar w, xs⟩)) : ∃ b n, Fired e v (.bar b n (if w then .sync else .arrive)) := by
  obtain ⟨i, ds, hfire, args, data, hp, -, -⟩ := h
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals cases hp
  all_goals exact ⟨_, _, hfire⟩

theorem sync_footprint {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v v' : State} {r : StepOut Loc}
    {ρ : Valuation} {c : Call} {a : Option Act} (hf : v.fault = false)
    (hseen : Seen ((ℓ.prog d).env t) v (some (c.eval ρ))) (h : Protocol.basic c a)
    (hv : Valid ((ℓ.prog d).env t) v r v') (hf' : v'.fault = false)
    (hr : Records t.1 a r) : SyncOnly r := by
  cases a with
  | none =>
    have hp := Protocol.plain_record hf hseen h hv hf'
    change Protocol.Plain _ _ c.tag r at hp
    generalize c.tag = tag at hp
    cases tag <;> simp only [Protocol.Plain] at hp
    all_goals first
      | obtain ⟨mt, rfl⟩ := hp
        exact rendezvous_footprint (t := t) (by simp [SyncOnly, Ev.fp])
      | subst r
        simp [SyncOnly, Ev.fp]
  | some a =>
    cases a <;> simp only [Protocol.basic, decide_eq_true_eq] at h
    case init b count =>
      obtain ⟨_, _, rfl⟩ := hr
      simpa [SyncOnly, Ev.fp] using mbar_footprint (c := t.1) ⟨h.1, h.2.1⟩
    case arrive b n tx =>
      obtain ⟨_, rfl⟩ := hr
      simpa [SyncOnly, Ev.fp] using mbar_footprint (c := t.1) ⟨h.1, h.2.1⟩
    case wait b parity =>
      obtain ⟨_, _, rfl⟩ := hr
      simpa [SyncOnly, Ev.fp] using mbar_footprint (c := t.1) ⟨h.1, h.2.1⟩
    case commit b =>
      obtain ⟨_, rfl⟩ := hr
      simpa [SyncOnly, Ev.fp, Access.signal] using mbar_footprint (c := t.1) ⟨h.1, h.2.1⟩
    case load => cases h
    case bar i k w =>
      obtain ⟨_, _, _, _, rfl⟩ := h
      obtain ⟨b, n, ⟨g, hc, hg⟩⟩ := seen_bar hseen
      obtain ⟨⟨mt, u, z⟩, hs⟩ := took hc hg hf hv
      cases w <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Bool.false_eq_true,
        ↓reduceIte, Option.pure_def, Option.bind_some] at hs <;> obtain ⟨id, _, count, _, size, _, hs⟩ := hs <;>
        rcases meetStep_cases hs with ⟨_, hstep, _⟩ | ⟨_, _, rfl⟩
      all_goals first
        | cases hf'
        | obtain ⟨bid, s₀, s₁, p, q, _, hrecord, _, _⟩ := hr
          have hsuffix := congrArg (fun out : StepOut Loc => out.own.drop 2) (hstep.symm.trans hrecord)
          simp only [syncEvs, List.cons_append, List.nil_append, List.drop_succ_cons,
            List.drop_zero] at hsuffix
          rw [hstep]
          apply rendezvous_footprint (t := t)
          rw [hsuffix]
          simp [SyncOnly, barEvs, Ev.fp, SyncWord, OffWord]

end Lachesis.FA4.Cut
