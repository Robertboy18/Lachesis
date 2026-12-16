import Proofs.FA4.Flow.Length
import Proofs.FA4.Flow.View

/-!
# The profile from the paths

Choose an exiting tape whenever the records have one. All projections therefore agree on which sites were passed on the way to an exit, even for a proposed stall.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {wins : Thread ℓ → Bool} {inspect : Inspection} {w : Bool} {f : Profile ℓ runs}
  {x : ThreadTape d runs t} {i j : Nat} {b : List Row} {r : Row} {s : Slice}

def Exits (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) : Prop :=
  ∃ v, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) v ∧ Exited ((ℓ.prog d).env t) v

structure Page (inspect : Inspection) (f : Profile ℓ runs) (x : ThreadTape d runs t) (b : List Row) : Prop where
  route : Route inspect (f.wins t) x b
  position : ∀ i, f.pos t i = point b i
  exit : Exits d runs t → Exited ((ℓ.prog d).env t) (x.st (runs t).length) ∧ (runs t).length = b.length

structure Book (inspect : Inspection) (d : KDecoded) (f : Profile ℓ runs) : Prop where
  input : Inputs ℓ d runs f.wins
  pages : ∀ t, ∃ (x : ThreadTape d runs t) (b : List Row), Page inspect f x b

/-- Build the profile from specified tapes. Keep each checked page
on its own tape so a later proof can use the actual register choices. -/
theorem book_on (h : Checked inspect d) (H : Inputs ℓ d runs wins)
    (hw : ∀ t : Thread ℓ, ∃! u : Thread ℓ, u.1 = t.1 ∧ u.2.val/32 = t.2.val/32 ∧ wins u)
    (he : ∀ {t} (x : ThreadTape d runs t), Exited ((ℓ.prog d).env t) (x.st (runs t).length) →
      (x.st (runs t).length).fault = false)
    (tape : ∀ t, ThreadTape d runs t)
    (ht : ∀ t, Exits d runs t → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    ∃ f : Profile ℓ runs, Book inspect d f ∧ ∀ t, ∃ b, Page inspect f (tape t) b := by
  choose path hp using fun t => Suffix.route h H (tape t)
  let f : Profile ℓ runs := ⟨fun t => point (path t),wins,hw,fun {t i j} hj hij =>
    (hp t).mono (lt_of_lt_of_le hj (hp t).length) hij⟩
  have page (t) : Page inspect f (tape t) (path t) := by
    refine ⟨hp t,fun _ => rfl,fun hx => ?_⟩
    exact ⟨ht t hx,(hp t).exited ⟨le_rfl,he _ (ht t hx)⟩ (ht t hx)⟩
  exact ⟨f,⟨H,fun t => ⟨_,_,page t⟩⟩,fun t => ⟨_,page t⟩⟩

theorem book (h : Checked inspect d) (H : Inputs ℓ d runs wins)
    (hw : ∀ t : Thread ℓ, ∃! u : Thread ℓ, u.1 = t.1 ∧ u.2.val/32 = t.2.val/32 ∧ wins u)
    (he : ∀ {t} (x : ThreadTape d runs t), Exited ((ℓ.prog d).env t) (x.st (runs t).length) →
      (x.st (runs t).length).fault = false) :
    ∃ f : Profile ℓ runs, Book inspect d f := by
  have ht (t : Thread ℓ) : ∃ x : ThreadTape d runs t, Exits d runs t →
      Exited ((ℓ.prog d).env t) (x.st (runs t).length) := by
    by_cases hx : Exits d runs t
    · obtain ⟨v,hv,hex⟩ := hx
      obtain ⟨x,heq⟩ := of_run hv
      exact ⟨x,fun _ => heq.symm ▸ hex⟩
    · obtain ⟨v,hv⟩ := H.run.1 t
      obtain ⟨x,_⟩ := of_run hv
      exact ⟨x,fun hh => (hx hh).elim⟩
  choose tape ht using ht
  obtain ⟨f,hf,-⟩ := book_on h H hw he tape ht
  exact ⟨f,hf⟩

namespace Page

variable (h : Page inspect f x b)
include h

theorem prior (hm : r ∈ b) : f.Prior d t r.point := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hm
  have he := point_eq (List.getElem?_eq_getElem hj)
  constructor
  · intro i hi hlt
    rw [h.position,← he] at hlt
    exact ⟨j,h.route.reflects hj (lt_of_lt_of_le hi h.route.length) hlt,(h.position j).trans he⟩
  · intro v hv hex
    exact ⟨j,by rw [(h.exit ⟨v,hv,hex⟩).2]; exact hj,(h.position j).trans he⟩

theorem listed {l : Log} (hm : ∀ pc c, Row.mk s pc c ∈ b ↔ (pc,c) ∈ l) : Listed d f t s l :=
  fun z hz => h.prior ((hm z.1 z.2).mpr hz)

theorem row (hi : i < (runs t).length) : ∃ r, b[i]? = some r ∧ f.pos t i = r.point ∧
    (x.st i).pc = r.pc ∧ Seen ((ℓ.prog d).env t) (x.st i) (r.effect ℓ (loadedBase x) t.1) := by
  have hm := List.getElem?_eq_getElem (lt_of_lt_of_le hi h.route.length)
  exact ⟨_,hm,(h.position i).trans (point_eq hm),h.route.seen hm (x.live_of_lt hi)⟩

theorem casesAt (hi : i < (runs t).length) :
    ∃ (s : Slice) (l : Log) (pc : Nat) (c : Option Call),
      s.Valid (passes ℓ t.1) (keys ℓ) t.2 ∧ s.Expected inspect ℓ d (loadedBase x) t (f.wins t) l ∧
      Listed d f t s l ∧ (pc,c) ∈ l ∧ f.pos t i = s.pos pc ∧ (x.st i).pc = pc ∧
      Seen ((ℓ.prog d).env t) (x.st i) (c.map (Call.eval (s.word ℓ (loadedBase x) t.1))) := by
  obtain ⟨⟨s,pc,c⟩,hg,hp,hpc,he⟩ := h.row hi
  have hm := List.mem_of_getElem? hg
  obtain ⟨ha,hs,-⟩ := h.route.bounds _ hm
  obtain ⟨l,hl,hr⟩ := h.route.complete s hs ha
  exact ⟨s,l,pc,c,hs,hl,h.listed hr,(hr _ _).mp hm,hp,hpc,he⟩

end Page

/-- Project any subset of the log checks, retaining the actual branch choices for effects whose values matter. -/
def Checks (inspect : Inspection) (d : KDecoded) (test : Check) : Prop :=
  ∀ ⦃a go u v l⦄, inspect d.body.toArray a go u v l → test a l

theorem Book.visit {test : Check} (h : Book inspect d f) (ht : Checks inspect d test) (t : Thread ℓ)
    (s : Slice) (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2) :
    ∃ l, test (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l ∧ Listed d f t s l := by
  obtain ⟨x,b,hp⟩ := h.pages t
  obtain ⟨l,⟨_,_,_,hl⟩,hm⟩ := hp.route.complete s hs (Slice.from_first s)
  exact ⟨l,ht hl,hp.listed hm⟩

end Lachesis.FA4.Cut
