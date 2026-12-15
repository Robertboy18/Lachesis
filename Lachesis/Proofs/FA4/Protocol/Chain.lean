import Proofs.FA4.Protocol.Consequences

/-!
# Following a chain of hand-offs backwards

Each step goes to an earlier wait of the contributor, then takes one
particular seat of a phase that wait requires. The last contributor
satisfies a predicate of its position, usually an earlier wait on the
original word. The proof takes the answers to earlier waits as a
parameter, so the induction validating those answers can use it too.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

def BeforeSlot (n k : Nat) (w : Word) (m : Nat) (x : Slot) : Prop :=
  ∀ t wins p, x.Fits t wins p → ∃ q s, q < p ∧ siteAt n k t wins q = some s ∧ s.returns = some (w,m)

inductive Chain (n k : Nat) (goal : Slot → Prop) : Slot → Prop
  | here {x} (done : goal x) : Chain n k goal x
  | via {x w m phase seat} (earlier : BeforeSlot n k w m x)
      (lt : phase < m) (bound : seat < w.mode.slots)
      (tail : Chain n k goal (slot n k w phase seat)) : Chain n k goal x

def Reuse (n k : Nat) (w : Word) (m j : Nat) : Prop :=
  Chain n k (BeforeSlot n k w m) (slot n k w m j)

def Guards (t : Nat) (p : Point) : Slot → Prop
  | .lane u q => u = t ∧ p < q
  | .elect warp q => warp = t/32 ∧ p < q

/-- A phase later than the desired one requires this particular wait.
It is enough to exhibit one such seat of that phase. -/
def Protected (n k t : Nat) (p : Point) (w : Word) (m : Nat) : Prop :=
  ∃ j, j < w.mode.slots ∧ ∀ u wins q s, siteAt n k u wins q = some s → s.sends = some (w,m,j) →
    Chain n k (Guards t p) (slot n k w m j)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {w : Word} {m j : Nat} {a e : E}
  {c : Fin ℓ.nctas} {x : Slot} {goal : Slot → Prop}

theorem prior_wait (hp : BeforeSlot (passes ℓ c.val) (keys ℓ) w m x)
    (h : Context d f G) (hc : t.1 = c) (hx : x.Fits t.2.val (f.wins t) p)
    (ha : AtRecord f G t p a) :
    ∃ q, (All f G).wait (c,w) m q ∧ G.Before q a := by
  subst c
  obtain ⟨q,s,hlt,hl,hs⟩ := hp _ _ _ hx
  obtain ⟨b,hq,hbef⟩ := ha.wait_before h.trace h.cut.events (s := s) hl hs hlt
  exact ⟨b,wait hl hs hq,hbef⟩

def Present (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (c : Fin ℓ.nctas) (x : Slot) (a : E) : Prop :=
  ∃ t : Thread ℓ, ∃ p s w m j, t.1 = c ∧ Label f t p s ∧ s.sends = some (w,m,j) ∧
    SendAt f G t p s a ∧ x = slot (passes ℓ c.val) (keys ℓ) w m j

theorem present (ha : (All f G).arr (c,w) m j a) :
    Present f G c (slot (passes ℓ c.val) (keys ℓ) w m j) a := by
  obtain ⟨_,_,_,_,h⟩ := ha
  exact ⟨_,_,_,_,_,_,h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

theorem Present.prior (ha : Present f G c x a) (h : Context d f G)
    (hp : BeforeSlot (passes ℓ c.val) (keys ℓ) w m x) :
    ∃ q, (All f G).wait (c,w) m q ∧ G.Before q a := by
  obtain ⟨_,_,_,_,_,_,hc,hl,hs,ha,rfl⟩ := ha
  exact prior_wait hp h hc (by rw [← hc]; exact (fits (keys_range ℓ).1 hl).get hs) ha.atRecord

theorem Chain.follow (path : Chain (passes ℓ c.val) (keys ℓ) goal x) (h : Context d f G)
    (ha : Present f G c x a) (ih : (All f G).Earlier G a) :
    ∃ y b, goal y ∧ Present f G c y b ∧ (b = a ∨ G.Before b a) := by
  induction path generalizing a with
  | here done => exact ⟨_,a,done,ha,.inl rfl⟩
  | via hp hlt hb _ rec =>
    obtain ⟨q,hq,hqa⟩ := ha.prior h hp
    obtain ⟨u,hu,hua,_⟩ := ih _ _ q hq hqa _ hlt _ hb
    have hbef := hua.trans hqa
    obtain ⟨y,b,hg,hy,hby⟩ := rec (present hu) (fun w m q hw hq => ih w m q hw (hq.trans hbef))
    exact ⟨y,b,hg,hy,.inr (hby.elim (fun e => e.symm ▸ hbef) (·.trans hbef))⟩

theorem Context.reuse (h : Context d f G) (ha : (All f G).arr (c,w) m j a)
    (ih : (All f G).Earlier G a) (hr : Reuse (passes ℓ c.val) (keys ℓ) w m j) :
    ∃ q, (All f G).wait (c,w) m q ∧ G.Before q a := by
  obtain ⟨x,b,hp,hb,hba⟩ := Chain.follow hr h (present ha) ih
  obtain ⟨q,hq,hqb⟩ := hb.prior h hp
  exact ⟨q,hq,hba.elim (fun e => e ▸ hqb) (hqb.trans ·)⟩

end Lachesis.FA4.Protocol
