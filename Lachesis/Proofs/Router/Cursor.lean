import Proofs.Router.Challenge
import Proofs.Kit.Flow.Return

/-! # Progress through ordinary records and register assertions at cuts -/

namespace Lachesis.Router
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {s z : State} {r : StepOut Loc}
  {pc m k δ p k' ε : Nat}

theorem Ordinary.keeps (h : Ordinary r) (hv : Valid y.env s r z) (hf : z.fault = false) :
    z.meets = s.meets ∧ z.elected = s.elected := by
  obtain ⟨_,g,i,_,hF⟩ := Warp.stepFacts hv
  have no : ¬(g.eval y.env s = some true ∧ i.mask.isSome) := by
    intro ⟨hg,hm⟩
    obtain ⟨o,ins,hx⟩ := hF.fires hg hm
    obtain ⟨st,hs,he⟩ := hx.mem
    exact h.2 st hs _ _ _ he
  refine ⟨by simp only [hF.meets hf,no,↓reduceIte,Nat.add_zero],hF.elected hf ?_⟩
  by_cases hg : g.eval y.env s = some true
  · have : ¬i.mask.isSome := fun hi => no ⟨hg,hi⟩
    right; cases i <;> first | rfl | exact (this rfl).elim
  exact .inl hg

/-- Take an ordinary step at the indicated PC and extend the certificate. -/
theorem At.advance (h : At y pc m k δ s) (hb : pc + δ ≤ 800)
    (hle : pc + δ + 1 ≤ p + ε) {P : State → Prop}
    (can : ∃ r z, Valid y.env s r z)
    (after : ∀ {i r z}, y.tape.st i = s → y.active i m → Trace y.t y.u y.rs i k →
      (7 ≤ m → Passed y.t y.rs i) → y.rs[i]? = some r → Valid y.env s r z →
      Ordinary r ∧ Trace y.t y.u y.rs (i+1) k' ∧ z.pc = p ∧ z.fault = false ∧ P z) :
    ∃ z, At y p m k' ε z ∧ P z := by
  obtain ⟨i,r,hs,hi,ha,ht,hw,hr,hv⟩ := h.step hb can
  obtain ⟨ho,ht',hp,hf,hz⟩ := after hs ha ht hw hr hv
  obtain ⟨hm,he⟩ := ho.keeps hv hf
  exact ⟨_,⟨hp,hm.trans h.count,hf,fun r => he.trans (h.vote r),i+1,rfl,
    (List.getElem?_eq_some_iff.mp hr).1,by omega,y.next ha hr ho,ht',
    fun h7 => (hw h7).later⟩,hz⟩

theorem At.silent (h : At y pc m k δ s) (hb : pc + δ ≤ 800)
    (hle : pc + δ + 1 ≤ p + ε) {P : State → Prop}
    (can : ∃ r z, Valid y.env s r z)
    (after : ∀ {r z}, Valid y.env s r z → r = ⟨[],[]⟩ ∧ z.pc = p ∧ z.fault = false ∧ P z) :
    ∃ z, At y p m k ε z ∧ P z := by
  apply h.advance hb hle can
  intro i r z _ _ ht _ hr hv
  obtain ⟨rfl,ha⟩ := after hv
  exact ⟨by simp [Ordinary],ht.next hr .empty,ha⟩

/-- The bindings needed at a router cut. A later definition of a register
is placed at the front, as at the repeated expert-selection block. -/
abbrev Regs := List (Nat × Nat)

def Knows (s : State) (b : Regs) : Prop :=
  ∀ ⦃x v⦄, b.lookup x = some v → s.regs x = some v

def Point (y : Challenge ℓ d) (pc m k δ : Nat) (b : Regs) : Prop :=
  ∃ s, At y pc m k δ s ∧ Knows s b

variable {b c : Regs} {x v : Nat}

theorem Knows.add (hr : Knows s b) (x v : Nat) : Knows (s.set x v) ((x,v)::b) := by
  intro a n ha
  by_cases he : a = x
  · simpa [List.lookup_cons,TState.set,he] using ha
  simp only [TState.set,he,↓reduceIte]
  exact hr (by simpa [List.lookup_cons,show (a == x) = false by simpa] using ha)

theorem Knows.change (hr : Knows s b) (he : z.regs = s.regs) : Knows z b := by
  intro x v hv
  rw [he]; exact hr hv

theorem Point.select (h : Point y pc m k δ b)
    (hc : ∀ z ∈ c, b.lookup z.1 = some z.2) : Point y pc m k δ c := by
  obtain ⟨s,ha,hr⟩ := h
  refine ⟨_,ha,fun x n hx => hr (hc (x,n) ?_)⟩
  obtain ⟨_,_,rfl,-⟩ := List.lookup_eq_some_iff.mp hx
  simp

theorem Point.keep (h : Point y pc m k δ b)
    (hc : c.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Point y pc m k δ c := by
  apply h.select
  induction c with
  | nil => simp
  | cons x xs ih => exact List.forall_mem_cons.mpr ⟨hc.1,ih hc.2⟩

theorem Point.pin (h : Point y pc m k δ ((x,v)::b)) {w : Nat} (he : v = w) :
    Point y pc m k δ ((x,w)::b) := he ▸ h

theorem Point.skip (h : Point y pc m k δ b) (hle : k ≤ k')
    (hn : ∀ j, k ≤ j → j < k' → ¬Needed y.t y.u j) : Point y pc m k' δ b := by
  obtain ⟨_,ha,hr⟩ := h
  exact ⟨_,ha.skip hle hn,hr⟩

theorem Point.relax (h : Point y pc m k δ b) (hle : δ ≤ ε) : Point y pc m k ε b := by
  obtain ⟨_,ha,hr⟩ := h
  exact ⟨_,ha.relax hle,hr⟩

theorem Point.start (y : Challenge ℓ d) :
    Point y 0 0 0 0 [(0,y.t.2.val),(1,y.t.1.val),(2,256),(3,ℓ.grid.1)] := by
  have regs := (ℓ.kenv d y.t.1 y.t.2).initial
  have hs := y.decoded.2.2.2.1
  refine ⟨_,At.start y,?_⟩
  intro x n hx
  change (ℓ.env d y.t.1 y.t.2).start.regs x = some n
  have hm : (x,n) ∈ [(0,y.t.2.val),(1,y.t.1.val),(2,256),(3,ℓ.grid.1)] := by
    obtain ⟨_,_,he,-⟩ := List.lookup_eq_some_iff.mp hx
    rw [he]; simp
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Env.start,regs,hs]
  · change some (y.t.2.val % ℓ.block.1) = some y.t.2.val
    rw [y.hc.block]; exact congrArg some (Nat.mod_eq_of_lt y.threads)
  · exact congrArg some (Nat.mod_eq_of_lt y.cta)
  · exact congrArg some (congrArg Prod.fst y.hc.block)
  · rfl

end Lachesis.Router
