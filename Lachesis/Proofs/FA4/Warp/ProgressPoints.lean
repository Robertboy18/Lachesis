import Proofs.FA4.Warp.Alignment
import Proofs.Kit.Flow.Tape

/-! # Meeting points of the roles

Every meeting except a correction warp's optional rescaling is mandatory
once selected by the role. Each optional block is decided by a ballot
whose vote every lane reads in common.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

def Meeting (d : KDecoded) (pc : Nat) : Prop := (d.body[pc]?).any fun x => x.2.mask.isSome

def optional (pc : Nat) : Prop := (3568 ≤ pc ∧ pc < 3784) ∨ (3793 ≤ pc ∧ pc < 4013)

def voteP (p : Point) : Point := {p with pc := if p.pc < 3784 then 3565 else 3790}

instance (d : KDecoded) (pc : Nat) : Decidable (Meeting d pc) := by unfold Meeting; infer_instance
instance (pc : Nat) : Decidable (optional pc) := by unfold optional; infer_instance

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs}

structure ProgressPoints (d : KDecoded) (f : Profile ℓ runs) : Prop where
  tapes : ∀ t, ∃ x : Lachesis.Flow.Tape ((ℓ.prog d).env t) (runs t),
    (∀ {i}, i < (runs t).length → (x.st i).pc = (f.pos t i).pc) ∧
    ((∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s) →
      Exited ((ℓ.prog d).env t) (x.st (runs t).length))
  prior : ∀ {t u : Thread ℓ} {p}, f.reached t p → Meeting d p.pc → ¬optional p.pc →
    u.1 = t.1 → u.2.val/32 = t.2.val/32 → f.Prior d u p
  ballot : ∀ {t p}, f.reached t p → optional p.pc → f.Prior d t (voteP p)
  inside : ∀ {t p q}, f.reached t p → optional p.pc → optional q.pc → voteP p = voteP q → f.Prior d t q
  straight : ∀ {t i}, i+1 < (runs t).length →
    ((3565 ≤ (f.pos t i).pc ∧ (f.pos t i).pc < 3568) ∨
      (3790 ≤ (f.pos t i).pc ∧ (f.pos t i).pc < 3793)) →
    (f.pos t (i+1)).outer = (f.pos t i).outer ∧ (f.pos t (i+1)).inner = (f.pos t i).inner

namespace ProgressPoints

variable {t u : Thread ℓ} {i j c w m n : Nat} {S : Nat → Prop}

/-- Each decoded FA4 rendezvous fires unconditionally with the required full membermask. -/
theorem full_mask (hd : decodeKernelText text = .ok d) {pc : Nat} {g : Guard Reg} {z : Instr Reg}
    (h : d.body[pc]? = some (g,z)) (hm : z.mask.isSome) : g = none ∧ z.mask = some (.imm full) := by
  have hu : (decodeKernelText text).toOption.map (fun d => d.body.all fun x =>
      !x.2.mask.isSome || (x.1.isNone && decide (x.2.mask = some (.imm full)))) = some true := by native_decide
  rw [hd] at hu
  replace hu := List.all_eq_true.mp (Option.some.inj hu) _ (List.mem_of_getElem? h)
  simpa [hm] using hu

theorem sites (h : ProgressPoints d f) {k j l o ins}
    (ho : ownAt runs t i k j = some (.meet l o ins)) : (f.pos t i).pc = o.site := by
  obtain ⟨x,hx,_⟩ := h.tapes t
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_,_,_,_,hf⟩ := stepFacts (x.step hr)
  exact (hx (List.getElem?_eq_some_iff.mp hr).1).symm.trans
    (hf.meet _ _ _ ⟨k,j,hm⟩).2.2.2.1.symm

theorem mark (h : ProgressPoints d f) (hd : decodeKernelText text = .ok d)
    (hi : i < (runs t).length) :
    Meeting d (f.pos t i).pc ↔ ∃ m, Visit (runs t) i (.meet t.1 (t.2.val / 32) m) := by
  obtain ⟨x,hx,_⟩ := h.tapes t
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,g,z,hcode,hfacts⟩ := stepFacts (x.step hr)
  rw [env_code,hx hi] at hcode
  simp only [Meeting,hcode,Option.any_some]
  constructor
  · intro hm
    obtain rfl := (full_mask hd hcode hm).1
    exact ⟨_,_,hr,hfacts.fires rfl hm⟩
  · rintro ⟨m,r,hr',o,ins,hm⟩
    cases Option.some.inj (hr'.symm.trans hr)
    exact (hfacts.meet _ _ _ hm).1

theorem required (h : ProgressPoints d f) (hd : decodeKernelText text = .ok d) :
    WarpPoints d f (fun pc => Meeting d pc ∧ ¬optional pc) := by
  refine ⟨h.sites,?_,fun hp hm => h.prior hp hm.1 hm.2⟩
  intro t i hi hm
  obtain ⟨_,hv⟩ := (h.mark hd hi).mp hm.1
  exact ⟨_,hv⟩

end ProgressPoints

theorem WarpPoints.word {t u : Thread ℓ} {i j c w m n : Nat} {S : Nat → Prop}
    (h : WarpPoints d f S) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hi : Visit (runs t) i (.meet c w m)) (hj : Visit (runs u) j (.meet c w n))
    (hs : S (f.pos t i).pc) (hij : f.pos t i = f.pos u j) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · obtain ⟨j',hj',hv⟩ := hj.prior hr hlt
    have hh := h.same hd hc hr hP hi hv hs
    exact absurd (f.inj hj.length (lt_trans hj' hj.length) (hij.symm.trans hh)) (Ne.symm hj'.ne)
  · exact heq
  · obtain ⟨i',hi',hv⟩ := hi.prior hr hgt
    have hh := h.same hd hc hr hP hj hv (hij ▸ hs)
    exact absurd (f.inj hi.length (lt_trans hi' hi.length) (hij.trans hh)) (Ne.symm hi'.ne)

end Lachesis.FA4
