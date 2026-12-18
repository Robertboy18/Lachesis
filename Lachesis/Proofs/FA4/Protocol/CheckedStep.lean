import Proofs.FA4.Protocol.Plain
import Proofs.FA4.Signals

/-! # Passing checked operands to the model's barrier steps -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Flow

variable {e : Env Nat Loc} {v v' : State} {r : StepOut Loc} {eff : Effect}
  {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {ρ : Valuation} {i : Instr Nat}
  {c : Call} {a : Act} {ds : List Nat} {j : Nat}

private def Signal (e : Env Nat Loc) (v : State) (eff : Effect) : Prop :=
  let val := v.val e
  match eff.tag with
  | .init => ∃ a n, Fired e v (.mbInit a n) ∧ [a,n].mapM val = some eff.args
  | .arrive => ∃ z a n tx, Fired e v (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) z a n tx) ∧
      [a,n,tx].mapM val = some eff.args
  | .parity => ∃ z a q hint, Fired e v (.waitLoop .acquire .cta z a .parity q [] z false hint) ∧
      [a,q].mapM val = some eff.args ∧ (hint.mapM val).isSome
  | .commit => ∃ a, Fired e v (.commit a none) ∧ [a].mapM val = some eff.args
  | .bar w => ∃ b n, Fired e v (.bar b n (if w then .sync else .arrive)) ∧ [b,n].mapM val = some eff.args
  | _ => True

private theorem hint_some {x : Option (Src Nat)} (h : (x.toList.mapM (v.val e)).isSome) :
    (x.mapM (v.val e)).isSome := by
  cases x with
  | none => rfl
  | some a => cases hs : v.val e a <;> simp [hs,List.mapM_cons] at h ⊢

set_option maxHeartbeats 800000 in
private theorem at_signal (hseen : Seen e v (some eff)) : Signal e v eff := by
  obtain ⟨i,ds,hfire,args,data,hp,ha,hd⟩ := hseen
  obtain ⟨tag,xs⟩ := eff
  simp only at hp ha
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals cases hp
  all_goals subst_vars
  all_goals first
    | exact trivial
    | exact ⟨_,_,hfire,ha⟩
    | exact ⟨_,_,_,_,hfire,ha⟩
    | exact ⟨_,_,_,_,hfire,ha,hint_some hd⟩
    | exact ⟨_,hfire,ha⟩

private theorem from_signal (hf : v.fault = false) (fire : Fired e v i)
    (h : SignalStep e v j i ds a) :
    (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → v'.fault = false → Records j (some a) r := by
  obtain ⟨_,hc,hg⟩ := fire
  exact ⟨h.1.valid hc hg hf,fun _ _ hv hf' => (h.2 _ _ (took hc hg hf hv) hf').2.2.2⟩

theorem basic_step {a : Option Act} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hf : v.fault = false) (hseen : Seen ((ℓ.prog d).env t) v (some (c.eval ρ)))
    (h : basic c a) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧ ∀ r v', Valid ((ℓ.prog d).env t) v r v' →
      v'.fault = false → Records t.1 a r := by
  have hx := at_signal hseen
  obtain ⟨hmb,hbar⟩ := signals hd hc t.1 t.2 v
  rcases a with _ | (_|_|_|_|_|_)
  · obtain ⟨he,hr⟩ := plain_step hf hseen h
    exact ⟨he,fun _ _ hv hf' => (hr _ _ hv hf').records⟩
  all_goals simp only [basic,decide_eq_true_eq] at h
  · obtain ⟨ha,hb,hk,hk',rfl⟩ := h
    obtain ⟨a,n,hfire,hs⟩ := hx
    obtain ⟨x,y,hx,hy,he⟩ := Warp.mapM_two hs
    cases he
    exact from_signal hf hfire ((hmb _ _ hx ha hb).1 _ _ hy hk hk')
  · obtain ⟨ha,hb,rfl,hu,rfl⟩ := h
    obtain ⟨z,a,n,tx,hfire,hs⟩ := hx
    obtain ⟨x,y,u,hx,hy,hu',he⟩ := Warp.mapM_three hs
    cases he
    exact from_signal hf hfire ((hmb _ _ hx ha hb).2.1 _ _ _ _ hy hu' hu)
  · obtain ⟨ha,hb,hp,rfl⟩ := h
    obtain ⟨z,a,q,hint,hfire,hs,hh⟩ := hx
    obtain ⟨x,y,hx,hy,he⟩ := Warp.mapM_two hs
    cases he
    exact from_signal hf hfire ((hmb _ _ hx ha hb).2.2.1 _ _ _ _ hy hp hh)
  · obtain ⟨ha,hb,rfl⟩ := h
    obtain ⟨a,hfire,hs⟩ := hx
    obtain ⟨x,hx,he⟩ := Warp.mapM_one hs
    cases he
    exact from_signal hf hfire (hmb _ _ hx ha hb).2.2.2
  · cases h
  · obtain ⟨hid,hk,hal,hw,rfl⟩ := h
    obtain ⟨b,n,hfire,hs⟩ := hx
    obtain ⟨x,y,hx,hy,he⟩ := Warp.mapM_two hs
    cases he
    apply from_signal hf hfire (hbar _ _ _ _ _ hx hid hy hk hal hw ?_)
    rw [Phased.peers_eq]
    have := hc.threads hd
    have := t.2.isLt
    omega

end Lachesis.FA4.Protocol
