import Proofs.Kit.Realizable.WaveEnd
import Proofs.Kit.Realizable.LaneCore

/-!
# The words a stalled batch needs to keep

In addition to its own meeting and barrier words, a stalled batch can
read a cluster round or an allocator. No blocked tail updates either.
Any lane can use Tensor Memory before it meets. No blocking condition
of a pending record reads those cells.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

def FixedWord : Loc → Prop
  | .alloc _ | .cround .. => True
  | _ => False

def Retains (R : Set Loc) (M L : Mem) : Prop := ∀ l, l ∈ R ∨ FixedWord l → L l = M l

structure Parked {ℓ : KLaunch} {d : KDecoded} (a : Cut ℓ d) (offers : Th ℓ → Option Offer)
    (S : Set (Th ℓ)) (R : Set Loc) : Prop where
  reserved : ∀ l ∈ R, ¬Cell l ∧ ¬FixedWord l
  run : ∀ M : Mem, M.Ok → Retains R a.memory M →
    ∃ xs : Timeline (Th ℓ),
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ N.Ok ∧ (∀ l ∉ R, ¬Cell l → N l = M l) ∧
      (∀ t ∈ S, ∃ r z, Posted a offers t r z ∧ Timeline.column xs t <+: stages r ∧
        ∀ L : Mem, L.Ok → Retains R N L → Stalled d L r (Timeline.column xs t).length) ∧
      (∀ t ∉ S, Timeline.column xs t = [])

namespace Parked

/-! ## A single stop for disjoint stalled groups

Run one group after the other. Each sees the original values of its
reserved words, and the second group preserves the words needed by the
first. The same final memory therefore witnesses all stalled reads. -/

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d} {offers : Th ℓ → Option Offer}
  {S T : Set (Th ℓ)} {R Q : Set Loc}

private theorem preserved {M N : Mem} (x : Parked a offers S R) (y : Parked a offers T Q)
    (rq : Disjoint R Q) (same : ∀ l ∉ R, ¬Cell l → N l = M l) : Retains Q M N := by
  rintro l (hl|hl)
  · exact same l (fun hr => Set.disjoint_left.mp rq hr hl) (y.reserved l hl).1
  · exact same l (fun hr => (x.reserved l hr).2 hl) (by rintro ⟨_,_,_,rfl⟩; exact hl)

theorem union (x : Parked a offers S R) (y : Parked a offers T Q)
    (st : Disjoint S T) (rq : Disjoint R Q) : Parked a offers (S ∪ T) (R ∪ Q) := by
  constructor
  · intro l h
    exact h.elim (x.reserved l) (y.reserved l)
  intro M hm keep
  obtain ⟨xs,scanX,okX,fixX,onX,offX⟩ := x.run M hm
    (fun l h => keep l (h.imp_left Or.inl))
  obtain ⟨ys,scanY,okY,fixY,onY,offY⟩ := y.run _ okX
    (fun l h => (preserved x y rq fixX l h).trans (keep l (h.imp_left Or.inr)))
  refine ⟨xs ++ ys,?_⟩
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨scanX.append scanY,okY,?_,?_,?_⟩
  · intro l hl hc
    exact (fixY l (fun h => hl (.inr h)) hc).trans (fixX l (fun h => hl (.inl h)) hc)
  · intro t ht
    rw [Timeline.column_append]
    rcases ht with ht|ht
    · rw [offY t (Set.disjoint_left.mp st ht),List.append_nil]
      obtain ⟨r,z,post,frames,block⟩ := onX t ht
      refine ⟨r,z,post,frames,fun L hL hl => block L hL ?_⟩
      exact fun l h => (hl l (h.imp_left Or.inl)).trans (preserved y x rq.symm fixY l h)
    · rw [offX t (Set.disjoint_left.mp st.symm ht),List.nil_append]
      obtain ⟨r,z,post,frames,block⟩ := onY t ht
      exact ⟨r,z,post,frames,fun L hL hl => block L hL (fun l h => hl l (h.imp_left Or.inr))⟩
  · intro t ht
    rw [Timeline.column_append,offX t (fun h => ht (.inl h)),offY t (fun h => ht (.inr h))]
    rfl

theorem collect {B : Type} (bs : Finset B) (crew : B → Set (Th ℓ)) (zone : B → Set Loc)
    (run : ∀ b ∈ bs, Parked a offers (crew b) (zone b))
    (disjoint : ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c → Disjoint (crew b) (crew c) ∧ Disjoint (zone b) (zone c)) :
    Parked a offers {t | ∃ b ∈ bs, t ∈ crew b} {l | ∃ b ∈ bs, l ∈ zone b} := by
  classical
  induction bs using Finset.induction_on with
  | empty =>
    constructor
    · simp
    intro M hm _
    exact ⟨[],trivial,hm,fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | @insert b bs hb ih =>
    have hx := run b (Finset.mem_insert_self _ _)
    have hy := ih (fun c hc => run c (Finset.mem_insert_of_mem hc))
      (fun c hc f hf => disjoint c (Finset.mem_insert_of_mem hc) f (Finset.mem_insert_of_mem hf))
    have hd (c) (hc : c ∈ bs) := disjoint b (Finset.mem_insert_self _ _) c
      (Finset.mem_insert_of_mem hc) (by rintro rfl; exact hb hc)
    have hs : {t | ∃ c ∈ insert b bs, t ∈ crew c} = crew b ∪ {t | ∃ c ∈ bs, t ∈ crew c} := by
      ext t; simp
    have hr : {l | ∃ c ∈ insert b bs, l ∈ zone c} = zone b ∪ {l | ∃ c ∈ bs, l ∈ zone c} := by
      ext l; simp
    rw [hs,hr]
    apply union hx hy
    · apply Set.disjoint_left.mpr
      rintro t ht ⟨c,hc,ht'⟩
      exact Set.disjoint_left.mp (hd c hc).1 ht ht'
    · apply Set.disjoint_left.mpr
      rintro l hl ⟨c,hc,hl'⟩
      exact Set.disjoint_left.mp (hd c hc).2 hl hl'

theorem stuck (geo : Layout.Facts ℓ d) (x : Parked a offers S R) (nonempty : S.Nonempty)
    (out : ∀ t ∉ S, Exited ((ℓ.prog d).env t) (a.s t))
    (off : ∀ t ∉ S, offers t = none) : Stuck ℓ d := by
  classical
  obtain ⟨xs,scan,ok,_,on,quiet⟩ := x.run a.memory (a.memory_ok geo) (fun _ _ => rfl)
  have whole (t : Th ℓ) : ∃ r z, t ∈ S →
      Posted a offers t r z ∧ Timeline.column xs t <+: stages r ∧
      Stalled d ((Timeline.events xs).foldl Effect.advance a.memory) r (Timeline.column xs t).length := by
    by_cases ht : t ∈ S
    · obtain ⟨r,z,post,frames,block⟩ := on t ht
      exact ⟨r,z,fun _ => ⟨post,frames,block _ ok (fun _ _ => rfl)⟩⟩
    · exact ⟨⟨[],[]⟩,a.s t,fun h => (ht h).elim⟩
  choose recOf dest ready using whole
  let w : Wave a := {
    group := S.toFinset, offers, recOf, dest, xs
    on := fun t h => (ready t (Set.mem_toFinset.mp h)).1
    off := fun t h => off t (mt Set.mem_toFinset.mpr h)
    frames := fun t h => (ready t (Set.mem_toFinset.mp h)).2.1
    quiet := fun t h => quiet t (mt Set.mem_toFinset.mpr h) }
  apply w.stuck scan
  · obtain ⟨t,ht⟩ := nonempty
    exact ⟨t,Set.mem_toFinset.mpr ht⟩
  · exact fun t h => (ready t (Set.mem_toFinset.mp h)).2.2
  · exact fun t h => out t (mt Set.mem_toFinset.mpr h)

end Parked

end Lachesis.Realizable
