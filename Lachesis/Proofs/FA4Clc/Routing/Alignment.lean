import Proofs.FA4Clc.Routing.Handoff

/-!
# Placing synchronization instructions in a profile

Label an instruction by its position and direction. The two halves of a
named sync share a record and the send precedes the wait. The actual list
is allowed to stop early. Ordered membership, closed under earlier
obligatory sites, suffices to identify every present contact by index.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow Flow.Barriers Front
open FA4 (Thread Point Profile)

def earlier (a b : Point × Direction) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 = .send ∧ b.2 = .wait

private theorem asymmetric {a b} (h : earlier a b) : ¬earlier b a := by
  intro h'
  rcases h with h | ⟨e,_,hx⟩ <;> rcases h' with h' | ⟨e',hy,_⟩
  · exact Point.irrefl _ (Point.trans h h')
  · exact Point.irrefl _ (e' ▸ h)
  · exact Point.irrefl _ (e ▸ h')
  · cases hx.symm.trans hy

def stamps (s : FA4.Site) : List (Moment LocalWord) :=
  (s.sends.toList.map fun (w,m,_) => ⟨localize w,.send,m⟩) ++
  (s.returns.toList.map fun (w,m) => ⟨localize w,.wait,m⟩)

def keys (row : List (Point × Moment LocalWord)) :=
  row.map fun x => (x.1,x.2.dir)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {f : Profile ℓ runs} {label : Thread ℓ → Point → FA4.Site → Prop}
  {clock : Thread ℓ → List (Moment LocalWord)} {marks : Thread ℓ → List (Nat × Pulse)}
  {rows : Thread ℓ → List (Point × Moment LocalWord)} {t : Thread ℓ}
  {xs : List (Nat × Pulse)} {row : List (Point × Moment LocalWord)}
  {ps : List Pulse}

def encountered (f : Profile ℓ runs) (t : Thread ℓ) (xs : List (Nat × Pulse)) :=
  xs.map fun z => (f.pos t z.1,direction z.2)

theorem aligned (ordered : (keys row).Pairwise earlier)
    (obs : Observed xs ps) (bound : ∀ {n z}, (n,z) ∈ xs → n < (runs t).length)
    (listed : ∀ {n z}, (n,z) ∈ xs → (f.pos t n,direction z) ∈ keys row)
    (prior : ∀ {p v}, (p,v) ∈ keys row → f.Prior d t p)
    (present : ∀ {p v}, (p,v) ∈ keys row → f.reached t p → (p,v) ∈ encountered f t xs) :
    encountered f t xs <+: keys row := by
  have left : (encountered f t xs).Pairwise earlier := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rcases obs.compare (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) lt with
      hn | ⟨eq,w,u,hp,hq⟩
    · exact .inl (f.mono (bound (List.getElem_mem hj)) hn)
    exact .inr ⟨congrArg (f.pos t) eq,congrArg direction hp,congrArg direction hq⟩
  apply Moment.initialSegment asymmetric left ordered
  · intro a ha
    obtain ⟨⟨n,z⟩,hz,rfl⟩ := List.mem_map.mp ha
    exact listed hz
  intro a ha
  obtain ⟨⟨n,z⟩,hz,rfl⟩ := List.mem_map.mp ha
  rintro ⟨p,v⟩ hp before
  have reached : f.reached t (f.pos t n) := ⟨n,bound hz,rfl⟩
  apply present hp
  rcases before with lt | ⟨eq,_⟩
  · exact FA4.prior_reached (prior hp) reached lt
  exact (show p = f.pos t n from eq).symm ▸ reached

/-- At a given pulse index, the point of the record and its direction
are fixed by the profile, even when two adjacent phases look the same. -/
theorem same_position (sub : encountered f t xs <+: keys row)
    {i n : Nat} {z : Pulse} (hit : xs[i]? = some (n,z)) :
    (keys row)[i]? = some (f.pos t n,direction z) := by
  have atI : (encountered f t xs)[i]? = some (f.pos t n,direction z) := by
    rw [encountered,List.getElem?_map,hit]; rfl
  obtain ⟨tail,eq⟩ := sub
  rwa [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).1]

theorem coordinates
    (phase : ∀ t, (rows t).map Prod.snd = clock t)
    (ordered : ∀ t, (keys (rows t)).Pairwise earlier)
    (sub : ∀ t, encountered f t (marks t) <+: keys (rows t))
    (contains : ∀ {t p s m}, label t p s → m ∈ stamps s → (p,m) ∈ rows t)
    (present : ∀ {t p s w m n}, label t p s → s.returns = some (w,m) →
      n < (runs t).length → f.pos t n = p → ∃ z, (n,z) ∈ marks t ∧ direction z = .wait)
    (source : ∀ {t p s n}, label t p s → f.pos t n = p →
      n < (runs t).length → named d ((tape t).st n).pc s) :
    Coordinates tape f label clock marks := by
  refine ⟨?_,?_,source⟩
  · intro t p s w m k hl hs
    have mem : (p,⟨localize w,.send,m⟩) ∈ rows t := by
      apply contains hl
      rw [stamps,hs]
      exact List.mem_append_left _ List.mem_cons_self
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    refine ⟨i,by rw [← phase,List.getElem?_map,hi]; rfl,?_⟩
    intro n z hit
    have eq := same_position (sub t) hit
    rw [keys,List.getElem?_map,hi] at eq
    exact (Prod.mk.inj (Option.some.inj eq)).1.symm
  intro t p s w m n hl hs hn hp
  obtain ⟨z,hm,hz⟩ := present hl hs hn hp
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hm
  have eq := same_position (sub t) hit
  rw [hp,hz] at eq
  have mem : (p,⟨localize w,.wait,m⟩) ∈ rows t := by
    apply contains hl
    rw [stamps,hs]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have eq' : (keys (rows t))[j]? = some (p,.wait) := by
    rw [keys,List.getElem?_map,hj]; rfl
  obtain rfl := Moment.same_index (ordered t) asymmetric eq eq'
  exact ⟨_,z,by rw [← phase,List.getElem?_map,hj]; rfl,hit⟩

end Lachesis.FA4Clc.Proof.Routing
