import Proofs.Kit.Realizable.Base

/-!
# Ranked admission for a selection of events

Use `Real.On.ranked` and `Ranked.admitted` for both whole runs and the done events of a stall.
The only unit reads that have to precede a plain write by `Dep` are MMA operands. A unit
may write and then report completion by a signal, itself a read.
-/

namespace Lachesis.Realizable

open Front Exec List Lachesis.Real
open Finish (Th)

/-! ## An MMA's unit does not signal

Only the MMA arm emits its issue. Its operands and any result precede
the tier reserved for signals, including when every row is masked. -/

section Mma

variable {R L : Type} [DecidableEq R] {env : Env R L}
  {d : Nat} {shape : Nat × Nat} {addr : Option Nat}

theorem mma_tier {T : Type} {rs : T → List (StepOut L)} {s t : TState R}
    {x : T} {i u j : Nat} {a : Access L Nat .unit}
    (h : Run env s (rs x) t) (asyncOp : ownAt rs x i 0 u = some (.issue (.mma d shape addr)))
    (acc : unitAt rs x i u j = some a) : tier a ≤ 2 := by
  simp only [unitAt,Option.bind_eq_some_iff] at acc
  obtain ⟨r,hr,bs,hu,ha⟩ := acc
  simp only [ownAt,hr,Option.bind_some,Option.bind_eq_some_iff] at asyncOp
  obtain ⟨st,hst,hi⟩ := asyncOp
  obtain ⟨y,z,hv⟩ := run_valid h (List.mem_of_getElem? hr)
  exact (unit_facts hv (List.mem_of_getElem? hu)).2 d shape addr
    (by rw [hst]; exact List.mem_of_getElem? hi) a (List.mem_of_getElem? ha)

end Mma

/-! ## Admission on any union of complete units and their issues

The rank of a unit event is its issuer's rank plus the digit recording
its tier and position. The digit fits before every later stage, so
reports across issues and pipeline pairs are ordered by the issues.
Within one issue the tiers order copies, MMA writes and signals.
Choosing a subset preserves these arguments by renaming each event
reference, including a copy's source, into the full execution. -/

variable {ℓ : KLaunch} {d : KDecoded}

namespace Prefix

variable (p : Prefix ℓ d)

/-- Every initial event is selected. The embedding preserves the model's
events, including references to the issuer and any copy source. -/
theorem ranked_on {E : Type} (ι : E → Node p.rs) (inj : Function.Injective ι)
    (init : ∀ l, ∃ e, ι e = ⟨.init l,trivial⟩)
    (event : ∀ e, Event.mapE ι ((Real.On (ℓ.prog d) p.rs ι (p.rank ∘ ι)).ev e) = p.full.ev (ι e))
    (ok : Answers (Real.On (ℓ.prog d) p.rs ι (p.rank ∘ ι))) :
    Ranked.Ranked (byRank (Real.On (ℓ.prog d) p.rs ι (p.rank ∘ ι)) (p.rank ∘ ι)) (p.rank ∘ ι) := by
  let H := byRank (Real.On (ℓ.prog d) p.rs ι (p.rank ∘ ι)) (p.rank ∘ ι)
  have map (e) : p.full.ev (ι e) = Event.mapE ι (H.ev e) := (event e).symm
  have hU : ∀ a b, UnitOrder H a b → (p.rank ∘ ι) a < (p.rank ∘ ι) b :=
    keyRank_units_of_map (P := ℓ.prog d) (ι := ι) (ρ := p.rank) (σ := Finish.ord) p.mono
      (fun t => closed (p.run t)) event rfl (fun h ha _ => mma_tier (p.run _) h ha)
  have zero (e) (h : H.IsInit e) : (p.rank ∘ ι) e = 0 := by
    obtain ⟨l,he⟩ := On.isInit (P := ℓ.prog d) (ι := ι) (σ := p.rank ∘ ι) h
    rw [Function.comp_apply,he]
    rfl
  have ne : ∀ a b, H.Overlap a b → a ≠ b → (p.rank ∘ ι) a ≠ (p.rank ∘ ι) b := by
    rintro a b ⟨l,ha,hb⟩ hn
    have fp (e) : p.full.fp (ι e) = H.fp e := by
      rw [Exec.fp,map,Exec.fp]
      cases H.ev e <;> rfl
    unfold full at fp
    exact keyRank_ne (P := ℓ.prog d) (ρ := p.rank) Finish.ord_inj _ _
      ⟨l,by rw [Exec.In,fp]; exact ha,by rw [Exec.In,fp]; exact hb⟩ (mt (@inj _ _) hn)
  refine On.ranked (P := ℓ.prog d) (σ := p.rank ∘ ι) zero init H.sc (fun _ _ => Iff.rfl) ne
    (fun a b h => keyRank_po p.mono _ _ (po_map (G := H) (ι := ι) (P := ℓ.prog d) (ρ := p.rank) event rfl a b h))
    hU ?_ ok.waits ok.reads
  · intro a b ha hb hn he
    have own (e) (h : H.ScFence e) : ∃ t, thd (ι e).val = some t := by
      apply thd_some
      apply not_init (P := ℓ.prog d) (ρ := p.rank) (e := ι e)
      obtain ⟨_,_,_,_,h⟩ := h
      rintro ⟨l,v,hv⟩
      change p.full.ev (ι e) = _ at hv
      rw [map,h] at hv
      cases hv
    obtain ⟨_,ht⟩ := own a ha
    obtain ⟨_,hu⟩ := own b hb
    exact hn (inj (Subtype.ext (keyRank_inj (κ := p.key) Finish.ord_inj (ι a).2 (ι b).2 ht hu he)))

#print axioms ranked_on

end Prefix

end Lachesis.Realizable
