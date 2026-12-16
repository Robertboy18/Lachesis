import Proofs.FA4.Invariance.Choices

/-!
# A common approximation table for every FA4 launch

The approximate instructions are independent steps of the serial construction.
Track each lane's register tape when growing a whole wave, then reuse
the maximal-cut proof to exclude a fault or a joint stop.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Realizable

variable {ℓ : KLaunch} {d : KDecoded} {φ : Nat → List Nat → Nat}

namespace Witness

/-- Keep the register tape and approximation choices for each prefix. -/
def Traced (φ : Nat → List Nat → Nat) (a : Realizable.Prefix ℓ d) : Prop :=
  ∀ t, ∃ x : ThreadTape d a.rs t, x.st (a.rs t).length = a.s t ∧ FixedApprox φ x

private theorem empty : Traced φ (initial ℓ d).toPrefix := by
  intro t
  obtain ⟨x,hx⟩ := Flow.of_run ((initial ℓ d).run t)
  exact ⟨x,hx,fun i h => by change i < ([] : List (StepOut Loc)).length at h; simp at h⟩

private theorem extend {a : Realizable.Cut ℓ d} (h : Traced φ a.toPrefix) (v : Wave a)
    (sel : ∀ t ∈ v.group, ApproxStep φ ((ℓ.prog d).env t) (a.s t) (v.dest t)) :
    Traced φ v.extended := by
  intro t
  obtain ⟨x,hx,chosen⟩ := h t
  let st (i : Nat) := if i ≤ (a.rs t).length then x.st i else v.state t
  have old {i} (hi : i ≤ (a.rs t).length) : st i = x.st i := ite_eq_left hi
  have next (ht : t ∈ v.group) : st ((a.rs t).length+1) = v.dest t := by
    simp [st,Wave.state,ht]
  have last : st (v.rs t).length = v.state t := by
    by_cases ht : t ∈ v.group
    · simp [Wave.rs,Wave.state,ht,next ht]
    · simp [Wave.rs,Wave.state,ht,st,hx]
  have prior (i) (hi : i ≤ (v.rs t).length) :
      Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((v.rs t).take i) (st i) := by
    by_cases small : i ≤ (a.rs t).length
    · rw [old small,Wave.rs]
      split
      · rw [List.take_append_of_le_length small]
        exact x.prior small
      · exact x.prior small
    have eq : i = (v.rs t).length := by
      have bound : (v.rs t).length ≤ (a.rs t).length + 1 := by
        unfold Wave.rs
        split <;> simp
      omega
    rw [eq,List.take_length,last]
    exact v.run t
  have steps (i r) (hr : (v.rs t)[i]? = some r) :
      Valid ((ℓ.prog d).env t) (st i) r (st (i+1)) ∧
      ApproxStep φ ((ℓ.prog d).env t) (st i) (st (i+1)) := by
    by_cases hi : i < (a.rs t).length
    · rw [old hi.le,old hi]
      rw [v.prior hi] at hr
      exact ⟨x.step hr,chosen i hi⟩
    obtain ⟨rfl,ht,rfl⟩ := v.last hr hi
    rw [old le_rfl,hx,next ht]
    exact ⟨(v.on t ht).valid,sel t ht⟩
  exact ⟨⟨st,(old (Nat.zero_le _)).trans x.start,fun {i} => prior i,
    fun {i r} h => (steps i r h).1⟩,last,fun i h => (steps i _ (List.getElem?_eq_getElem h)).2⟩

end Witness

open Witness in
/-- Every legal approximation function, one that returns an allowed
result wherever PTX allows one (`Witness.possible` builds one), has a
complete admitted execution of every contract launch of this decoded
kernel using it throughout. -/
theorem common_choices (hd : decodeKernelText text = .ok d) (hφ : Legal d φ)
    (hc : Contract ℓ d) :
    ∃ (E : Type) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E), RunsWith φ ℓ d G ∧ G.Admitted := by
  obtain ⟨hu,⟨n,hn⟩,hh⟩ := safe hd hc
  have h := maximal hd (single_of hd).1 (single_of hd).2 (Proof.barrier_counts hd)
    (Proof.elements hd hc) hu ⟨n,fun rs hr E G hx ha => (hn rs hr E G hx ha).1⟩ hh (Traced φ) empty
  have hcut : ∃ a : Realizable.Cut ℓ d, Traced φ a.toPrefix ∧
      ∀ t, Exited ((ℓ.prog d).env t) (a.s t) := by
    apply h
    · intro a pa geo t g i line off r z valid
      obtain ⟨r',z',hv,hs,hm,hc,hwrites,hfail,selected⟩ :=
        replay (c:=t.1) (t:=t.2) geo (a.memory_ok geo) hφ line off valid
      obtain ⟨v,b,hb,ht,hz⟩ := one (a:=a) (t:=t) geo hv hs hm hc
        (fun _ _ _ h => hwrites.actions _ h) (fun x hx => (hwrites.actions x hx).data) hfail
      refine ⟨b,?_,v.longer ⟨t,by rw [ht]; simp⟩ b hb⟩
      rw [hb]
      apply extend pa
      intro u hu
      obtain rfl := Finset.mem_singleton.mp (ht ▸ hu : u ∈ ({t} : Finset (Thread ℓ)))
      rw [hz]
      exact selected
    · intro a pa dep v
      exact extend pa v fun t _ => dependent (dep t)
  obtain ⟨a,pa,hex⟩ := hcut
  obtain ⟨hr,E,G,he,ha⟩ := a.sound a.ok
  choose x hx using pa
  exact ⟨E,G,⟨a.rs,hr,he,fun t => ⟨x t,by rw [(hx t).1]; exact hex t,(hx t).2⟩⟩,ha⟩

#print axioms common_choices

end Lachesis.FA4.Out
