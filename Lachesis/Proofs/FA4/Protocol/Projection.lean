import Proofs.FA4.Protocol.Normalize
import Proofs.FA4.Protocol.Needed
import Proofs.FA4.Protocol.CheckedStep
import Proofs.FA4.Matrix.Inspect

/-! # Recover the phase-labelled trace from inspected intervals -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Flow
open Cut (Slice Frame Check View Listed)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {p : Point} {test : Check}
  {s : Slice} {pc base n k u : Nat} {l : Log} {w : Bool}
  {c : Call} {v v' : State} {r : StepOut Loc} {a : Option Act}

theorem inspected {c : Option Call} (hs : s.Valid n k u) (hk : 0 < k)
    (hi : inspect (s.frame n k u w) l) (hm : (pc,c) ∈ l) :
    check (roleAt n k u w (s.pos pc)) c := by
  rw [← action_eq hs hk]
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).1 _ hm

theorem protocol (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l) (hm : (pc,some c) ∈ l)
    (hf : v.fault = false) (hseen : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))
    (htag : handles c.tag) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧ ∀ r v', Valid ((ℓ.prog d).env t) v r v' →
      v'.fault = false → Records t.1 (role ℓ t.1 t.2 w (s.pos pc)) r := by
  have h := inspected hs (keys_range ℓ).1 hi hm
  simp only [check,htag,ite_true] at h
  exact basic_step hd hc hf hseen h

theorem prior {a : Act} (view : View test d f)
    (le : ∀ x l, test x l → inspect x l)
    (h : role ℓ t.1 t.2 (f.wins t) p = some a) :
    f.Prior d t p := by
  obtain ⟨hs,hc⟩ := demanded h
  obtain ⟨l,ht,hl⟩ := view.visit t _ hs
  have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (le _ _ ht)).2 _ hc
  rw [action_eq hs (keys_range ℓ).1] at hm
  unfold role at h
  change roleAt _ _ _ _ p = some a at h
  change ((roleAt _ _ _ _ p).isNone || _) = true at hm
  rw [h] at hm
  simp only [Option.isNone_some,Bool.false_or,List.any_eq_true] at hm
  obtain ⟨⟨pc,c⟩,hz,he⟩ := hm
  have he : pc = p.pc := beq_iff_eq.mp he
  subst pc
  exact hl _ hz

theorem external_signal {ρ : Valuation} (h : check a (some c)) (ht : handles c.tag = false) :
    a = Matrix.signal (c.eval ρ) := by
  simp only [check,ht,Bool.false_eq_true,ite_false,other] at h
  split at h
  · obtain ⟨tag,xs⟩ := c
    rename_i he
    change tag = .loadBox at he
    subst tag
    simp only at h
    split at h
    · exact of_decide_eq_true h
    cases h
  obtain ⟨tag,xs⟩ := c
  cases tag <;> first | contradiction | exact Option.isNone_iff_eq_none.mp h

end Lachesis.FA4.Protocol
