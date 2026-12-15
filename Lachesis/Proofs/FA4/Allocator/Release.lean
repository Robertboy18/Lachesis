import Proofs.FA4.Allocator.Slot
import Proofs.FA4.Matrix.Execution

/-! # The releases in the drain

Surrendering the permit updates one word. Deallocation has two accesses
at the same stage, with disjoint footprints. A failed meeting supplies
neither access and cannot occur in an exited run.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c : Nat} {a a' : E}

theorem give_lt_free : drain ℓ c 1106 < drain ℓ c 1110 :=
  .inr ⟨rfl,.inr ⟨rfl,by change 1106 < 1110; decide⟩⟩

namespace Context

variable (H : Context d f G)
include H

theorem surrender (ht : Lead c t) (hp : f.reached t (drain ℓ c 1106)) :
    ∃ a v, Here f G t (drain ℓ c 1106) 2 a ⟨[.alloc c],.rmw .weak .relinquish none v⟩ := by
  obtain ⟨i,hi,hp⟩ := hp
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,_,s,mt,v,he⟩ := H.trace.give hr (by rw [hp]; rfl)
  have hlead := ProgressPoints.performs (d := d) H.full ht.2
  obtain ⟨a,ha⟩ := H.events.own_of (k := 2) (j := 0)
    (x := .acc ⟨[.alloc c],.rmw .weak .relinquish none v⟩) hr
    (by rw [he,←ht.1]; simp [syncEvs,hlead])
  exact ⟨a,v,_,hp,ha⟩

theorem same_give (ht : Lead c t)
    (ha : At f G t (drain ℓ c 1106) 2 a) (ha' : At f G t (drain ℓ c 1106) 2 a') : a = a' := by
  obtain ⟨i,hi,hp⟩ := ha.reached
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,_,s,mt,v,he⟩ := H.trace.give hr (by rw [hp]; rfl)
  have hlead := ProgressPoints.performs (d := d) H.full ht.2
  exact ha.same_event ha' H.events.upTo hr hp
    (x := .acc ⟨[.alloc t.1],.rmw .weak .relinquish none v⟩)
    (by rw [he]; simp [syncEvs,hlead])

theorem free_stage (ht : Lead c t)
    (ha : (∃ a, At f G t (drain ℓ c 1110) 2 a) ∨
      ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s) :
    ∃ i r v w, (runs t)[i]? = some r ∧ f.pos t i = drain ℓ c 1110 ∧
      r.own[2]? = some [.acc ⟨[.alloc c],.rmw .weak (.dealloc 0 16) none v⟩,
        .acc ⟨rectangle c 0 128 512,.rmw .weak (.dealloc 0 16) none w⟩] := by
  have hp : f.reached t (drain ℓ c 1110) := by
    rcases ha with ⟨_,ha⟩ | ⟨s,hs,he⟩
    · exact ha.reached
    rw [← ht.1]
    exact (H.trace.prior ht.warp).2.2.exit hs he
  obtain ⟨i,hi,hp⟩ := hp
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,_,x,hb,hfree⟩ := H.trace.free hr (by rw [hp]; rfl)
  obtain rfl : x = 0 := H.zero hb
  rcases hfree with ⟨s,mt,v,w,he⟩ | ⟨⟨m,ins,he⟩,hn⟩
  · have hlead := ProgressPoints.performs (d := d) H.full ht.2
    exact ⟨i,_,v,w,hr,hp,by rw [he,← ht.1]; simp [syncEvs,hlead]⟩
  rcases ha with ⟨_,ha⟩ | ⟨s,hs,hex⟩
  · obtain ⟨_,_,hy,_⟩ := ha.find H.events.upTo hr hp
    simp [he] at hy
  exact (hn _ hs hex).elim

theorem same_free (ht : Lead c t)
    (ha : At f G t (drain ℓ c 1110) 2 a) (ha' : At f G t (drain ℓ c 1110) 2 a')
    (hov : G.Overlap a a') : a = a' := by
  obtain ⟨i,r,v,w,hr,hp,hf⟩ := H.free_stage ht (.inl ⟨_,ha⟩)
  obtain ⟨name,hinj,_,hn,_⟩ := H.events
  have named {a : E} (hat : At f G t (drain ℓ c 1110) 2 a) :
      name a = .own t i 2 0 ∧ G.fp a = [.alloc c] ∨
      name a = .own t i 2 1 ∧ G.fp a = rectangle c 0 128 512 := by
    obtain ⟨_,x,_,he⟩ := hat.find H.events.upTo hr hp
    obtain ⟨_,j,heq,hname,ho⟩ := Prog.own_name hn he
    cases heq
    rw [ownAt,hr,Option.bind_some,hf,Option.bind_some] at ho
    rcases j with _ | _ | j <;> simp at ho
    · subst x; exact .inl ⟨hname,by simp [Exec.fp,he,Ev.fp]⟩
    · subst x; exact .inr ⟨hname,by simp [Exec.fp,he,Ev.fp]⟩
  obtain ⟨l,hl,hl'⟩ := hov
  rcases named ha with ⟨hna,hfa⟩ | ⟨hna,hfa⟩ <;>
    rcases named ha' with ⟨hnb,hfb⟩ | ⟨hnb,hfb⟩ <;> try exact hinj (hna.trans hnb.symm)
  all_goals
    simp only [Exec.In,hfa,hfb,List.mem_singleton] at hl hl'
    subst l
    simp [mem_rectangle] at *

end Context
end Lachesis.FA4.Allocator
