import Proofs.FA4.Stats.Sites
import Proofs.FA4.Stats.Touch
import Proofs.FA4.Protocol.Emission
import Proofs.FA4.Staging.Proxy

/-!
# Conflict order and coverage of the statistics exchange

Any writer through the observed phase precedes the read by the named
barrier. Later writers require the mbarrier returned by the reader. Two
stores to the same byte always belong to the same softmax lane.
-/

namespace Lachesis.FA4.Stats

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution Link)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {b b' : Cell ℓ} {wr wr' : Bool} {e x : E} {l : Loc}

private theorem Hit.plain (h : Hit f G t b wr e) :
    G.tcgen05 e = false ∧ G.proxy e = .generic := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;>
    simp [Exec.tcgen05,Exec.proxy,he]

private theorem Hit.cause (h : Hit f G t b wr e) (h' : Hit f G t' b' wr' x)
    (hne : e ≠ x) (hp : G.BasePath e x) : G.Cause e x :=
  .inl ⟨hne,.inl ⟨⟨e,x,.refl,.refl,.single hp⟩,
    h.plain.2.trans h'.plain.2.symm,.inl h.plain.2⟩⟩

variable (H : Execution d f G) (T : Trace d f)

include H

private theorem Hit.publish (h : Hit f G t b false e) (u : b'.Uses t' true)
    (hc : t'.1 = t.1) (hr : b'.row = b.row) (hm : b'.phase ≤ b.phase) :
    ∃ p q, b'.point true < p ∧ q < b.point false ∧ Link f G t' p t q := by
  obtain ⟨p,hp,hs⟩ := u.send f
  obtain ⟨q,hq,hw⟩ := h.uses.receive f
  rw [hr] at hs
  exact ⟨p,q,hp,hq,H.bar hs hw h.point.reached hq hc hm⟩

private theorem Hit.retired (h : Hit f G t b false e) (h' : Hit f G t' b' true x)
    (hc : t.1 = t'.1) (hr : b.row = b'.row) (hm : b.phase < b'.phase) (hne : e ≠ x) :
    G.Cause e x := by
  obtain ⟨p,hp,ha⟩ := h.uses.retire f
  obtain ⟨q,hq,hw⟩ := h'.uses.reuse f
  rw [hr] at ha
  have link := H.arrive ha hw
    (prior_reached (H.labels.prior hw.role) h'.point.reached hq) hc hm
  exact h.cause h' hne (Staging.transfer H link h.point h'.point hp hq h.plain.1 h'.plain.1)

include T

theorem Touch.order (h : Touch f G e) (h' : Touch f G x) (hl : G.In e l) (hl' : G.In x l)
    (hw : G.Writes e) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain ⟨t',b',wr',h'⟩ := h'
  obtain rfl := h.writes.mp hw
  obtain ⟨hc,hr,-⟩ := h.overlap h' hl hl'
  cases wr'
  · rcases le_or_gt b.phase b'.phase with hm | hm
    · obtain ⟨p,q,hp,hq,link⟩ := h'.publish H h.uses hc hr hm
      exact .inl (h.cause h' hne (Staging.transfer H link h.point h'.point hp hq
        h.plain.1 h'.plain.1))
    exact .inr (h'.retired H h hc.symm hr.symm hm hne.symm)
  have ht : t = t' := Prod.ext hc (Fin.ext ((show t.2.val = b.row from h.uses.2).trans
    (hr.trans (show t'.2.val = b'.row from h'.uses.2).symm)))
  subst t'
  rcases Point.trichotomy (b.point true) (b'.point true) with hp | hp | hp
  · exact .inl (h.cause h' hne (Exec.path_plain (h.point.po H.events.upTo h'.point hp)
      (.inl h.plain.1) h'.plain.1))
  · have hx := h'.point
    rw [← hp] at hx
    obtain ⟨n,hn,hi⟩ := h.point.reached
    have hget := List.getElem?_eq_getElem hn
    obtain ⟨_,he⟩ := T.record hget h.uses hi
    exact (hne (h.point.same_event hx H.events.upTo hget hi (by rw [he]; rfl))).elim
  exact .inr (h'.cause h hne.symm (Exec.path_plain (h'.point.po H.events.upTo h.point hp)
    (.inl h'.plain.1) h.plain.1))

theorem Touch.cover (h : Touch f G e) (hl : G.In e l) (hr : G.Reads e) :
    ∃ x, Touch f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain rfl := h.read.mp hr
  obtain ⟨t',hc,ht⟩ := H.of_cta t b.row (by have := b.bound; omega)
  have hu : b.Uses t' true := ⟨by rw [hc]; exact h.uses.1,ht⟩
  obtain ⟨p,q,hp,hq,link⟩ := h.publish H hu hc rfl le_rfl
  obtain ⟨n,hn,hi⟩ := prior_reached (T.prior hu) link.sent hp
  have hget := List.getElem?_eq_getElem hn
  obtain ⟨v,he⟩ := T.record hget hu hi
  obtain ⟨x,hx⟩ := H.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨four t'.1 b.addr,.write .weak v⟩) hget (by rw [he]; rfl)
  have h' : Hit f G t' b true x := ⟨hu,⟨n,_,hn,hi,hx⟩,n,v,hx⟩
  have hw := h'.writes.mpr rfl
  have hne : x ≠ e := by rintro rfl; cases h.writes.mp hw
  refine ⟨x,⟨_,_,_,h'⟩,hw,h'.byte.mpr ?_,hne,
    h'.cause h hne (Staging.transfer H link h'.point h.point hp hq h'.plain.1 h.plain.1)⟩
  rw [hc]
  exact h.byte.mp hl

end Lachesis.FA4.Stats
