import Proofs.Kit.Warp.Sites

/-! An indexed broadcast from a uniform operand preserves the issuing lane's bits.
The supplier follows from the semantics of a successful shuffle, even after a stalled prefix. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {C : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s s' : TState Reg} {r : StepOut Loc}

/-- A uniform offer at this visit suffices, independently of how
the participating lanes were proved to agree. -/
theorem shuffle_of_agreement (hr : (ℓ.prog d).Runs runs)
    (same : ∀ {u : Fin ℓ.nctas × Fin ℓ.nthreads} {k j i' k' j' : Nat}
      {l : Loc} {o o' : Offer} {ins ins' : Offers},
      ownAt runs t i k j = some (.meet l o ins) →
      ownAt runs u i' k' j' = some (.meet l o' ins') → o.site = s.pc → o.arg = o'.arg)
    {dst pred : Reg} {a b mask : Src Reg} {mt : Meet}
    (hi : (runs t)[i]? = some r)
    (hstep : Instr.step ((ℓ.prog d).env t) s (.shfl .idx dst pred a b (.imm 31) mask) mt = some (r, s'))
    (hf : s'.fault = false) :
    ∃ x, s.val ((ℓ.prog d).env t) a = some x ∧ s'.regs = ((s.set dst (x % 2 ^ 32)).set pred 1).regs := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
  obtain ⟨x, hx, vb, _, vc, hc', hstep⟩ := hstep
  obtain rfl : 31 = vc := Option.some.inj hc'
  rw [shflSrc_idx_last (by decide) (by decide)] at hstep
  obtain ⟨⟨k, j, hm⟩, s0, hs0, he⟩ := meetStep_unfaulted hstep hf
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hs0
  have h : ownAt runs t i k j = some (.meet (((ℓ.prog d).env t).meet s.meets) ⟨s.pc, x % 2 ^ 32⟩ mt.1) := by
    simpa [ownAt, hi] using hm
  obtain ⟨_, _, _, _, _, h', _⟩ := (hr.2.1 _ _ _ _ _ _ _ h _ o).1 ho
  have ha : x % 2 ^ 32 = o.arg := same h h' rfl
  exact ⟨x, hx, by rw [ha]; exact he⟩

theorem shuffle (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    {g : Guard Reg} {dst pred : Reg} {a b mask : Src Reg} {mt : Meet}
    (hi : (runs t)[i]? = some r)
    (hcode : d.body[s.pc]? = some (g, .shfl .idx dst pred a b (.imm 31) mask))
    (hstep : Instr.step ((ℓ.prog d).env t) s (.shfl .idx dst pred a b (.imm 31) mask) mt = some (r, s'))
    (hf : s'.fault = false) :
    ∃ x, s.val ((ℓ.prog d).env t) a = some x ∧ s'.regs = ((s.set dst (x % 2 ^ 32)).set pred 1).regs := by
  refine shuffle_of_agreement hr ?_ hi hstep hf
  intro u k j i' k' j' l o o' ins ins' h h' site
  exact (meet_sites hc hb hr hP h h').2
    (by simp [Checked, checkedI, site, hcode]) (by simp [site, hcode])

end Lachesis.Warp
