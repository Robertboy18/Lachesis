import Proofs.FA4.Staging.Events
import Proofs.FA4.Protocol.Emission

/-! # Unique output writers

An output tensor box is drained by the elected lane of one epilogue warp in one pass. A staging word is written by one correction lane and one component of a vector.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At)
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {e x : E} {l : Loc} {c i g k r : Nat}

theorem Shipped.write (h : Shipped d f G e) : G.Writes e ∧ ¬G.Reads e := by
  obtain ⟨_,_,_,_,_,_,_,_,he,-⟩ := h
  simp [Exec.Reads,Exec.Writes,Exec.acc?,he,Lachesis.Op.reads,Lachesis.Op.writes]

theorem Shipped.output (h : Shipped d f G e) (hl : G.In e l) :
    ∃ i g u n, Output.Writes ℓ d (.o i g u) n ∧ ℓ.allocLoc 1 n = some l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := h
  exact ⟨_,_,_,hd l hl⟩

theorem Shipped.unique (H : Execution d f G) (T : Trace d f) (hc : Contract ℓ d)
    (h : Shipped d f G e) (h' : Shipped d f G x) (hl : G.In e l) (hl' : G.In x l) : e = x := by
  obtain ⟨t,i,g,u,j,rd,dst,drain,he,hs⟩ := h
  obtain ⟨t',i',g',u',j',rd',dst',drain',he',hs'⟩ := h'
  have hj := drain.payload.point
  have hj' := drain'.payload.point
  obtain ⟨n,ho,hn⟩ := hs _ hl
  obtain ⟨n',ho',hn'⟩ := hs' _ hl'
  obtain rfl := allocLoc_inj hn hn'
  obtain ⟨hw,rfl,rfl⟩ := Output.o.inj (hc.output_inj ho ho')
  obtain ⟨hcta,rfl⟩ := work_inj (by rw [← hc.grid_size]; exact t.1.isLt)
    (by rw [← hc.grid_size]; exact t'.1.isLt) hw
  obtain rfl := f.winner drain.winner drain'.winner (Fin.ext hcta) (drain.warp.trans drain'.warp.symm)
  obtain ⟨m,r₀,hr,hp,hrec⟩ := T.at_point (occurs (a := .store g u) drain.tile
    ⟨drain.warp,drain.winner,rfl,drain.half,drain.box⟩) hj.reached
  obtain ⟨src,dst₀,v,rfl,-⟩ := hrec
  obtain rfl := At.same_event hj hj' H.events.upTo hr hp rfl
  obtain ⟨name,hinj,_,hnm,-⟩ := H.events
  have heq := hj.single H.events.upTo hr hp rfl
  obtain ⟨_,u₀,hid,hnj,-⟩ := Prog.own_name hnm heq
  cases hid
  have unit {a r : E} {fp : List Loc} (ha : G.ev a = .unit j ⟨fp,.copy r⟩) :
      name a = .unit t m 0 1 := by
    obtain ⟨_,_,q,k,_,_,hname,hget,hb,hissue,hmap⟩ := Prog.unit_name hnm ha
    rw [hnj] at hissue
    cases hissue
    rw [hr] at hget
    cases hget
    cases u₀ with
    | succ _ => simp at hb
    | zero =>
      rcases k with _|_|k
      · cases hb; cases hmap
      · exact hname
      · simp at hb
  exact hinj ((unit he).trans (unit he').symm)

private theorem word_inj {k' sh : Nat} (h : word c sh k = word c sh k') : k = k' := by
  have hh := congrArg List.head? h
  change some (shared c (sh+k*4+0)) = some (shared c (sh+k'*4+0)) at hh
  simp [shared] at hh
  omega

theorem Write.unique (H : Execution d f G) (T : Trace d f) (h : Write f G t i g r k e)
    (h' : Write f G t i g r k x) : e = x := by
  obtain ⟨n,r₀,hr,hp,hrec⟩ := T.at_point
    (occurs (a := .vector g r) h.tile ⟨h.lane,rfl,h.half,h.vector⟩) h.point.reached
  obtain ⟨-,es,hes,hlen,hvec⟩ := hrec
  obtain ⟨name,hinj,_,hnm,-⟩ := H.events
  have uniq {a : E} (ha : Write f G t i g r k a) : name a = .own t n 0 k := by
    obtain ⟨m,_,hm,hp',he⟩ := ha.point
    obtain rfl := f.inj (List.getElem?_eq_some_iff.mp hr).1 hm (hp.trans hp'.symm)
    obtain ⟨_,_,hev⟩ := ha.ev
    rw [hev] at he
    cases he
    obtain ⟨_,j,ht,hname,hown⟩ := Prog.own_name hnm hev
    cases ht
    rw [ownAt,hr,Option.bind_some,hes] at hown
    change es[j]? = _ at hown
    have hj : j < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hown).1
    obtain ⟨_,hj'⟩ := hvec j hj
    rw [hown] at hj'
    obtain ⟨heq,_⟩ := Access.mk.inj (Ev.acc.inj (Option.some.inj hj'))
    rw [word_inj heq]
    exact hname
  exact hinj ((uniq h).trans (uniq h').symm)

end Lachesis.FA4.Staging
