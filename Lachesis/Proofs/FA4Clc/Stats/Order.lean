import Proofs.FA4Clc.Stats.Sites
import Proofs.FA4Clc.Stats.Touch
import Proofs.FA4.Protocol.Emission

/-!
# Ordering the statistic at each row

The named barrier orders every earlier store before this load.
A later store requires the return of the row from this load.
The same producer lane owns a given row across the entire stream.
-/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow
open FA4 (Thread Point Profile prior_reached four)
open FA4.Protocol (At)
open FA4.Matrix (Link)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {b b' : Cell w} {wr wr' : Bool} {e x : E} {l : Loc}

private theorem Hit.plain (h : Hit f G t b wr e) :
    G.tcgen05 e = false ∧ G.proxy e = .generic := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;>
    simp [Exec.tcgen05,Exec.proxy,he]

private theorem Hit.cause (h : Hit f G t b wr e) (h' : Hit f G t' b' wr' x)
    (hne : e ≠ x) (hp : G.BasePath e x) : G.Cause e x :=
  .inl ⟨hne,.inl ⟨⟨e,x,.refl,.refl,.single hp⟩,
    h.plain.2.trans h'.plain.2.symm,.inl h.plain.2⟩⟩

variable (H : Execution w f tape G)

include H

private theorem transfer {p p' q q' : Point} (link : Link f G t p t' q)
    (hx : At f G t p' 0 e) (hy : At f G t' q' 0 x)
    (hp : p' < p) (hq : q < q') (he : G.tcgen05 e = false) (hx' : G.tcgen05 x = false) :
    G.BasePath e x := by
  obtain ⟨_,_,_,_,ha,hb,hp',ha',hb'⟩ := link
  exact (Exec.path_plain (hx.po H.input.matrix.events.upTo ha hp) (.inl he) ha').trans
    (hp'.trans (Exec.path_plain (hb.po H.input.matrix.events.upTo hy hq) (.inl hb') hx'))

private theorem Hit.publish (h : Hit f G t b false e) (u : b'.Uses t' true)
    (hc : t'.1 = t.1) (hr : b'.row = b.row) (hm : b'.phase ≤ b.phase) :
    ∃ p q, b'.point true < p ∧ q < b.point false ∧ Link f G t' p t q := by
  obtain ⟨p,hp,hs⟩ := u.send f
  obtain ⟨q,hq,hw⟩ := h.uses.receive f
  rw [hr] at hs
  have reached := prior_reached (H.input.site hw).1 h.point.reached hq
  obtain ⟨-,x,y,h1,h2,-,ho,hy⟩ :=
    H.input.flow.hand hw rfl reached hc hs rfl (Nat.lt_succ_of_le hm)
  obtain ⟨ha,hb,hc'⟩ := Exec.Obs.path H.input.matrix.admitted ho hy
  exact ⟨p,q,hp,hq,x,y,2,3,h1,h2,hb,ha,hc'⟩

private theorem Hit.retired (h : Hit f G t b false e) (h' : Hit f G t' b' true x)
    (hc : t.1 = t'.1) (hr : b.row = b'.row) (hm : b.phase < b'.phase) (hne : e ≠ x) :
    G.Cause e x := by
  obtain ⟨p,hp,ha⟩ := h.uses.retire f
  obtain ⟨q,hq,hw⟩ := h'.uses.reuse f
  rw [hr] at ha
  have reached := prior_reached (H.input.site hw).1 h'.point.reached hq
  obtain ⟨-,a,y,h1,h2,-,ho,hy⟩ := H.input.flow.hand hw rfl reached hc ha rfl hm
  obtain ⟨ha',hb,hc'⟩ := Exec.Obs.path H.input.matrix.admitted ho hy
  have link : Link f G t p t' q := ⟨a,y,0,1,h1,h2,hb,ha',hc'⟩
  exact h.cause h' hne (transfer H link h.point h'.point hp hq h.plain.1 h'.plain.1)

variable (hd : decodeKernelText text = .ok d)
include hd

theorem Touch.order (h : Touch w f G e) (h' : Touch w f G x) (hl : G.In e l) (hl' : G.In x l)
    (hw : G.Writes e) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain ⟨t',b',wr',h'⟩ := h'
  obtain rfl := h.writes.mp hw
  obtain ⟨hc,hr,-⟩ := h.overlap h' hl hl'
  cases wr'
  · rcases le_or_gt b.phase b'.phase with hm | hm
    · obtain ⟨p,q,hp,hq,link⟩ := h'.publish H h.uses hc hr hm
      exact .inl (h.cause h' hne (transfer H link h.point h'.point hp hq
        h.plain.1 h'.plain.1))
    exact .inr (h'.retired H h hc.symm hr.symm hm hne.symm)
  have ht : t = t' := Prod.ext hc (Fin.ext ((show t.2.val = b.row from h.uses.2).trans
    (hr.trans (show t'.2.val = b'.row from h'.uses.2).symm)))
  subst t'
  rcases Point.trichotomy (b.point true) (b'.point true) with hp | hp | hp
  · exact .inl (h.cause h' hne (Exec.path_plain (h.point.po H.input.matrix.events.upTo h'.point hp)
      (.inl h.plain.1) h'.plain.1))
  · have hx := h'.point
    rw [← hp] at hx
    obtain ⟨n,hn,hi⟩ := h.point.reached
    have hget := List.getElem?_eq_getElem hn
    obtain ⟨_,he⟩ := H.record hd hget h.uses hi
    exact (hne (h.point.same_event hx H.input.matrix.events.upTo hget hi (by rw [he]; rfl))).elim
  exact .inr (h'.cause h hne.symm (Exec.path_plain (h'.point.po H.input.matrix.events.upTo h.point hp)
    (.inl h'.plain.1) h.plain.1))

theorem Touch.cover (h : Touch w f G e) (hl : G.In e l) (hr : G.Reads e) :
    ∃ x, Touch w f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain rfl := h.read.mp hr
  obtain ⟨t',home,ht⟩ := H.input.matrix.lane b.row (by have := b.bound; omega)
  have hu : b.Uses t' true := ⟨home,ht⟩
  have hc := home.trans h.uses.1.symm
  obtain ⟨p,q,hp,hq,link⟩ := h.publish H hu hc rfl le_rfl
  obtain ⟨n,hn,hi⟩ := prior_reached (H.prior hu) link.sent hp
  have hget := List.getElem?_eq_getElem hn
  obtain ⟨v,he⟩ := H.record hd hget hu hi
  obtain ⟨x,hx⟩ := H.input.matrix.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨four t'.1 b.addr,.write .weak v⟩) hget (by rw [he]; rfl)
  have h' : Hit f G t' b true x := ⟨hu,⟨n,_,hn,hi,hx⟩,n,v,hx⟩
  have hw := h'.writes.mpr rfl
  have hne : x ≠ e := by rintro rfl; cases h.writes.mp hw
  refine ⟨x,⟨_,_,_,h'⟩,hw,h'.byte.mpr ?_,hne,
    h'.cause h hne (transfer H link h'.point h.point hp hq h'.plain.1 h.plain.1)⟩
  rw [hc]
  exact h.byte.mp hl

end Lachesis.FA4Clc.Proof.Stats
