import Proofs.FA4.Flow.Script

/-!
# Length and endpoints of a checked thread

The position index counts slots in the two nested loops. Increasing through those slots gives a uniform bound even when the choices of the two ballots vary with every iteration.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {wins : Thread ℓ → Bool} {inspect : Inspection} {w : Bool}
  {x : ThreadTape d runs t} {i j : Nat} {b : List Row} {r : Row}

def point (b : List Row) (i : Nat) : Point := (b[i]?.map Row.point).getD ⟨0,0,0⟩

theorem point_eq (hi : b[i]? = some r) : point b i = r.point := by simp [point,hi]

abbrev Route (inspect : Inspection) (w : Bool) (x : ThreadTape d runs t) (b : List Row) : Prop :=
  Suffix inspect w x Slice.first 0 b

namespace Suffix

theorem route (h : Checked inspect d) (H : Inputs ℓ d runs wins) (x : ThreadTape d runs t) :
    ∃ b, Route inspect (wins t) x b :=
  build h H x _ (Slice.first_valid _ _ _) 0 (fun _ => rfl) (Slice.ready_zero H.decode H.contract x _)

variable (h : Route inspect w x b)
include h

theorem mono (hj : j < b.length) (hij : i < j) : point b i < point b j := by
  have hi := lt_trans hij hj
  rw [point_eq (List.getElem?_eq_getElem hi),point_eq (List.getElem?_eq_getElem hj)]
  exact List.pairwise_iff_getElem.mp h.ordered _ _ hi hj hij

theorem reflects (hi : i < b.length) (hj : j < b.length) (he : point b i < point b j) : i < j := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
  · exact hlt
  · exact absurd he (Point.irrefl _)
  · exact absurd (Point.trans he (h.mono hi hlt)) (Point.irrefl _)

theorem range (hi : i < b.length) : (point b i).InRange ℓ t.1 d.body.length := by
  rw [point_eq (List.getElem?_eq_getElem hi)]
  obtain ⟨-,hs,hp⟩ := h.bounds _ (List.getElem_mem hi)
  exact hs.in_range rfl rfl hp

theorem size (hc : Contract ℓ d) :
    b.length ≤ d.body.length * (tiles ℓ + 1) * (2^24 + 1) := by
  have lower {j : Nat} (hj : j < b.length) : j ≤ (point b j).index (keys ℓ) d.body.length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hi := Nat.lt_of_succ_lt hj
      exact Nat.lt_of_le_of_lt (ih hi) (Point.index_lt (h.range hi) (h.mono hj (Nat.lt_succ_self _)))
  by_cases he : b.length = 0
  · exact he ▸ Nat.zero_le _
  have hi : b.length-1 < b.length := by omega
  have := Nat.lt_of_le_of_lt (lower hi) (Point.index_bound hc (h.range hi))
  omega

theorem length : (runs t).length ≤ b.length := by
  by_contra! hi
  have hex := h.finish (by simpa using x.live_of_lt hi)
  rw [Nat.zero_add] at hex
  have hv := x.step (List.getElem?_eq_getElem hi)
  simp [Valid,show _ = none from hex] at hv

theorem seen (hi : b[i]? = some r) (hl : x.Live i) :
    (x.st i).pc = r.pc ∧ Seen ((ℓ.prog d).env t) (x.st i) (r.effect ℓ (loadedBase x) t.1) := by
  obtain ⟨he,hc,_⟩ := h.follows i r hi (by simpa using hl)
  simpa only [Nat.zero_add] using And.intro he hc

theorem exited (hl : x.Live (runs t).length) (he : Exited ((ℓ.prog d).env t) (x.st (runs t).length)) :
    (runs t).length = b.length := by
  refine h.length.eq_or_lt.resolve_right fun hi => ?_
  have hp := (h.seen (List.getElem?_eq_getElem hi) hl).1
  obtain ⟨-,_,hq⟩ := h.bounds _ (List.getElem_mem hi)
  change d.body[(x.st (runs t).length).pc]? = none at he
  rw [hp,List.getElem?_eq_getElem hq] at he
  contradiction

theorem endpoint (hl : x.Live (runs t).length) (he : ¬ Exited ((ℓ.prog d).env t) (x.st (runs t).length)) :
    (runs t).length < b.length := by
  refine h.length.lt_of_ne fun heq => he ?_
  simpa [← heq] using h.finish (by simpa [← heq] using hl)

theorem pc (hi : i < (runs t).length) : (x.st i).pc = (point b i).pc := by
  have hm := List.getElem?_eq_getElem (lt_of_lt_of_le hi h.length)
  rw [point_eq hm]
  exact (h.seen hm (x.live_of_lt hi)).1

theorem entry (hi : b[i]? = some r) (he : r.s = Slice.first) (hl : x.Live i) : x.First 0 i := by
  refine ⟨Nat.zero_le _,fun j _ hj => ?_⟩
  rw [h.pc (lt_of_lt_of_le hj hl.1),(h.seen hi hl).1]
  have hlt := h.mono (List.getElem?_eq_some_iff.mp hi).1 hj
  rw [point_eq hi] at hlt
  change Point.Lt _ _ at hlt
  simp only [Point.Lt,Row.point,he,Slice.pos,Slice.first] at hlt
  omega

end Suffix

end Lachesis.FA4.Cut
