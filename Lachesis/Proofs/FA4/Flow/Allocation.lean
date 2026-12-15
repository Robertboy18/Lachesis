import Proofs.FA4.Flow.Paths
import Proofs.FA4.Flow.Scalar
import Proofs.FA4.Flow.Grant
import Proofs.FA4.Allocator.Slot

/-!
# Allocation on a path

The grant and address load are in the entry and the two releases in the drain. Keep the address symbolic while identifying the accesses. This avoids using the agreement of a meeting as a premise to prove that agreement.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)
open Allocator (drain readSlot)

def resource (pc : Nat) : Bool := pc == 556 || pc == 559 || pc == 1106 || pc == 1110

def request (pc : Nat) : Call :=
  if pc = 556 then ⟨.alloc,[.lit 1304,.lit 512]⟩
  else if pc = 559 then ⟨.load (.sp .shared) 4 1,[.lit 1304]⟩
  else if pc = 1106 then ⟨.relinquish,[]⟩
  else ⟨.dealloc,[baseAddress,.lit 512]⟩

def portion (pc : Nat) : Stage := if pc < 1106 then .entry else .drain

def allocCheck : Check := fun a l =>
  (l.all fun z => !resource z.1 ||
    (a.t/32 == 12 && a.stage == portion z.1 && z.2 == some (request z.1))) &&
  ([556,559,1106,1110].all fun pc =>
    a.t/32 != 12 || a.stage != portion pc || l.any fun z => z.1 == pc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {inspect : Inspection} {f : Profile ℓ runs} {i j pc : Nat} {r : StepOut Loc}
  {x : ThreadTape d runs t} {s : Slice} {b : List Row} {l : Log} {c : Option Call} {w : Bool}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

def place (ℓ : KLaunch) (c pc : Nat) : Point :=
  if pc < 1106 then ⟨0,0,pc⟩ else drain ℓ c pc

theorem alloc_case (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hl : allocCheck (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l)
    (hm : (pc,c) ∈ l) (hp : resource pc) :
    t.2.val/32 = 12 ∧ s.pos pc = place ℓ t.1 pc ∧ c = some (request pc) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).1 _ hm
  simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,Slice.frame] at h
  refine ⟨h.1.1,?_,h.2⟩
  have ha := h.1.2
  have hh := hs.2.2.2
  by_cases he : pc < 1106
  · have ho : s.o = 0 := by
      simp only [Slice.stage,portion,ite_eq_left he] at ha
      split_ifs at ha
      assumption
    have hj : s.j = 0 := by omega
    simp [place,he,Slice.pos,ho,hj]
  · have ho : passes ℓ t.1 < s.o := by
      simp only [Slice.stage,portion,ite_eq_right he] at ha
      split_ifs at ha
      assumption
    rw [hs.end_eq ho]
    simp [place,he,Slice.pos,Slice.last,drain]

theorem alloc_present {a : Frame} (hl : allocCheck a l)
    (hw : a.t / 32 = 12) (ha : a.stage = portion pc) (hp : pc ∈ [556,559,1106,1110]) :
    (pc,some (request pc)) ∈ l := by
  have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).2 pc hp
  simp only [hw,ha,bne_self_eq_false,Bool.false_or,List.any_eq_true,beq_iff_eq] at hm
  obtain ⟨⟨j,c⟩,hc,hej⟩ := hm
  change j = pc at hej
  subst j
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).1 _ hc
  have hrc : resource pc := by simpa [resource,or_assoc] using hp
  simp only [hrc,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hh
  rwa [← hh.2]

theorem Suffix.slot_prior (hb : Route inspect w x b) (ht : Checks inspect d allocCheck)
    (hw : t.2.val / 32 = 12) :
    Row.mk Slice.first 559 (some (request 559)) ∈ b := by
  obtain ⟨l,⟨_,_,_,hl⟩,hm⟩ := hb.complete _ (Slice.first_valid _ _ _) (Slice.from_first _)
  exact (hm _ _).mpr (alloc_present (ht hl) hw (by simp [Slice.frame,Slice.stage,Slice.first,portion]) (by simp))

/-- Read the symbolic address back from the tape. Also works on another tape with the same records. -/
theorem Suffix.address (hb : Route inspect w x b) {wins : Thread ℓ → Bool} (H : Inputs ℓ d runs wins)
    (ht : Checks inspect d allocCheck) (hw : t.2.val / 32 = 12)
    (hr : b[i]? = some ⟨s,1110,c⟩) (hl : x.Live i) (hs : s.pos 1110 = drain ℓ t.1 1110) :
    Allocator.Base runs t (loadedBase x) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hb.slot_prior ht hw)
  have he : point b j = ⟨0,0,559⟩ := point_eq hj
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have hi' := (List.getElem?_eq_some_iff.mp hr).1
  have hlt : j < i := by
    apply hb.reflects hj' hi'
    rw [he,point_eq hr]
    change _ < s.pos 1110
    rw [hs]
    exact .inl (Nat.succ_pos _)
  have hlen := lt_of_lt_of_le hlt hl.1
  have hjx := x.live_of_lt hlen
  obtain ⟨hpc,hseen⟩ := hb.seen hj hjx
  have hread := (scalar_effects H.decode H.contract (t := t) hjx.2).1 280 (by decide) (by decide) hseen
  have hh := List.getElem?_eq_getElem hlen
  obtain ⟨v,y,hv,hy,hreg⟩ := hread.2 _ _ (x.step hh)
  refine ⟨v,j,hh.trans (congrArg some hv),?_⟩
  have hver : x.visit 0 559 = j := by
    have hpc' : (x.st j).pc = 559 := hpc
    rw [← hpc',x.visit_eq (hb.entry hj rfl hjx)]
  rw [loadedBase,hver,hreg hpc,Option.getD_some]
  exact hy

end Lachesis.FA4.Cut
