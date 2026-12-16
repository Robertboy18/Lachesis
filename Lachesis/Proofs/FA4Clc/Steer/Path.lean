import Proofs.FA4Clc.Steer.Branch

/-! # An itinerary through the variable-sized tiles of one CTA -/

namespace Lachesis.FA4Clc.Proof.Work

open Flow Flow.Barriers Flow.Barriers.Walk Front
abbrev Stop := Walk.Point Node
variable {ℓ : KLaunch} (w : Work ℓ)

def key (a : Part) (t k : Nat) : Node :=
  if a == .halt then (.halt,0,0) else (a,t%2,k%6)

def atCut (a : Part) (t k i : Nat) : Stop :=
  ⟨key a t k,w.view t i,t⟩

def entering (t k : Nat) :=
  w.atCut (if t = 0 then .entry else .answer (decide (t ≤ w.stream.extra))) t k 0

def inside (t k i : Nat) := w.atCut (w.part t i) t (k+1+i) i

def halt := w.atCut .halt (w.stream.extra+1) 0 0

inductive Edge : Stop → Stop → Prop
  | peel {t k} : t ≤ w.stream.extra → (t = 0 → k = 0) →
      Edge (w.entering t k) (w.inside t k 0)
  | key {t k i} : i < w.extra t → Edge (w.inside t k i) (w.inside t k (i+1))
  | tail {t k} : Edge (w.inside t k (w.extra t)) (w.entering (t+1) (k+1+w.extra t))
  | exit {k} : Edge (w.entering (w.stream.extra+1) k) w.halt

variable {w} {a b : Stop}

private theorem step {p q : Part} {t k u m i j : Nat} (edge : q ∈ follows p)
    (clock : u = t+q.tail.toNat)
    (atQ : advance (key p t k) q = key q u m)
    (guard : Rules.Correct (w.view t i) (tests p q))
    (turn : ∀ yes, q = .answer yes → (w.stream.payload t).testBit clcSuccess = yes)
    (change : w.Counters t i p q j) :
    refinement.Legal (w.atCut p t k i) (w.atCut q u m j) := by
  subst u
  have tag (p : Part) (t k : Nat) : (key p t k).1 = p := by simp [key]; split <;> simp_all
  simp only [Refinement.Legal,refinement,atCut,tag]
  exact ⟨List.mem_map.mpr ⟨q,edge,atQ⟩,rfl,w.tests_ok t i p q guard turn,w.rewrite t i p q j change⟩

private theorem next_key {p q : Part} (hp : p ≠ .halt) (hq : q.iter ∨ q = .peel) (t k : Nat) :
    advance (key p t k) q = key q t (k+1) := by
  cases q <;> simp_all [Part.iter,key,advance,Nat.mod_add_mod]

private theorem not_done (w : Work ℓ) (t i : Nat) : w.part t i ≠ .halt := by
  unfold part; split_ifs <;> simp

theorem Edge.legal (h : w.Edge a b) : refinement.Legal a b := by
  cases h with
  | @peel t k valid _ =>
    unfold inside entering
    rw [show w.part t 0 = .peel from rfl]
    cases t with
    | zero =>
      apply step (by simp [follows]) rfl (next_key (by simp) (.inr rfl) ..)
      · intro z hz
        change z ∈ [(first,Term.var 10),(initialPair,Term.var 17)] at hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact w.first_tile _
        obtain rfl := List.mem_singleton.mp hz
        exact w.first_pair _
      · intro _ h; contradiction
      · intro x; contradiction
    | succ t =>
      simp only [Nat.succ_ne_zero,ite_false,valid,decide_true]
      apply step (by simp [follows]) rfl (next_key (by simp) (.inr rfl) ..)
      · intro _ h; contradiction
      · intro _ h; contradiction
      · intro x; contradiction
  | @key t k i lt =>
    have eq : w.following t i = w.part t (i+1) := ite_eq_left lt
    have it : (w.part t (i+1)).iter := by rw [←eq,iter,decide_eq_true_eq]; exact lt
    have tail : (w.part t (i+1)).tail = false := by rw [←eq,isTail]; simp [lt]
    unfold inside
    rw [←Nat.add_assoc (k+1) i 1]
    apply step (eq ▸ w.follow t i) (by simp [tail]) (next_key (w.not_done t i) (.inl it) ..)
    · rw [←eq]; exact w.branches t i lt.le
    · intro yes ok; rw [ok] at it; contradiction
    · simpa only [eq,ite_eq_left lt] using w.legal_counters t i
  | @tail t k =>
    let yes := decide (t < w.stream.extra)
    have eq : w.following t (w.extra t) = .answer yes := by simp [following,yes]
    have e := w.follow t (w.extra t)
    rw [eq] at e
    unfold inside entering
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    change refinement.Legal _ (w.atCut (.answer yes) _ _ _)
    apply step e rfl
    · simp [Work.key,not_done,advance,Nat.mod_add_mod,Part.tail]
    · rw [←eq]; exact w.branches _ _ le_rfl
    · intro y hy
      cases hy
      exact Bool.eq_iff_iff.mpr (by simp [yes,w.stream.more])
    · intro it; contradiction
  | exit =>
    unfold entering halt
    simp only [Nat.succ_ne_zero,ite_false,Nat.not_succ_le_self,decide_false]
    apply step (by simp [follows]) rfl rfl
    · intro _ h; contradiction
    · intro _ h; contradiction
    · intro it; contradiction

private theorem inner (w : Work ℓ) (t k i : Nat) :
    refinement.project (w.inside t k i) = .inner (t%2) ((k+1+i)%6) := by
  simp only [Refinement.project,refinement,inside,atCut,part]
  split_ifs <;> rfl

theorem Edge.coarse (h : w.Edge a b) :
    refinement.project b ∈ Proof.next (refinement.project a) := by
  cases h with
  | @peel t k _ here =>
    rw [inner]
    cases t with
    | zero => rw [here rfl]; exact List.mem_cons_self
    | succ t => simp [entering,atCut,Refinement.project,Work.key,refinement,label,Proof.next,Nat.mod_add_mod]
  | key => rw [inner,inner]; simp [Proof.next,Nat.mod_add_mod,Nat.add_assoc]
  | tail => rw [inner]; simp [entering,atCut,Refinement.project,Work.key,refinement,label,Proof.next,Nat.mod_add_mod]
  | exit => simp [entering,atCut,Refinement.project,Work.key,refinement,label,halt,Proof.next]

#print axioms Edge.legal
end Lachesis.FA4Clc.Proof.Work
