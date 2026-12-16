import Proofs.FA4.Flow.Book
import Proofs.FA4.Output.Lane
import Proofs.Kit.Value.Registers
import Proofs.Kit.Value.Registers.Path

/-!
# The score-to-probability segment of one softmax lane

Use the mandatory S read and P warp barrier of the safety trace as endpoints.
The inner index is the key block, so an arbitrary number of tiles and blocks
requires just the two decoded shapes, peeled and repeated.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)
open Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {inspect : Cut.Inspection}
  {x : ThreadTape d runs t} {rows : List Cut.Row} {i : Nat}

def first (peel : Bool) : Nat := Lane.pc ⟨.score,0,0⟩ (!peel).toNat

def width (peel : Bool) : Nat := warpPC (!peel).toNat - first peel

def code (d : KDecoded) (peel : Bool) : List Line :=
  (d.body.drop (first peel)).take (width peel)

private theorem straight (hd : decodeKernelText text = .ok d) (peel : Bool) :
    Tape.straight d.body (first peel) (width peel) := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      [false,true].all fun p => Tape.straight d.body (first p) (width p)) = some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) peel (by cases peel <;> simp)

theorem location (hp : Cut.Page inspect f x rows) (hi : i < (runs t).length) :
    (x.st i).pc = (f.pos t i).pc := by
  obtain ⟨r,_,hr,he,_⟩ := hp.row hi
  rw [hr]
  exact he

private theorem ends (tr : Trace d f) (hb : Matrix.Soft b t) :
    f.Prior d t (b.lane .score 0) ∧ f.Prior d t b.warpP := by
  have hg := hb.group
  have := b.hg
  have ht : b.tile+1 ≤ passes ℓ t.1 := by rw [hb.cta]; exact b.ht
  have hz := b.hz
  constructor
  · obtain ⟨h,h',_⟩ := hb.score_layout (j := 0) (by decide)
    exact tr.required (.inr ⟨h,.inl h'⟩)
  · apply tr.mandatory
    refine ⟨Nat.succ_pos _,ht,?_,?_⟩
    · by_cases h : b.z = 0 <;> simp only [Block.warpP, Block.atKey, warpPC, h, ↓reduceIte] <;> rfl
    · simp only [Block.warpP,Block.atKey,warpPC,Site.stage]
      split_ifs <;> omega

def Scores (b : Block ℓ c) (t : Thread ℓ) (f : Profile ℓ runs) (S : Nat → Nat) : Prop :=
  ∀ j < 4, ∀ k < 32, ∀ i r, (runs t)[i]? = some r →
    f.pos t i = b.lane .score j → ∃ ls v,
      r.unit[0]?.bind (·[k]?) = some ⟨ls,.read .weak (.feed .tmem) v⟩ ∧
      v.part 32 0 = some (S (32*j+k))

structure Visit (b : Block ℓ c) (f : Profile ℓ runs) (x : ThreadTape d runs t) (i : Nat) : Prop where
  before : i + width (b.z == 0) < (runs t).length
  path : Origin.Segment x i (code d (b.z == 0))
  atPos : ∀ k ≤ width (b.z == 0), f.pos t (i+k) = b.atKey (first (b.z == 0)+k)

/-- A straight decoded segment between two observations of a single
tile and key. Every interposed position has those same two indices. -/
theorem indexed {tile z start span j : Nat}
    (loc : ∀ {k}, k < (runs t).length → (x.st k).pc = (f.pos t k).pc)
    (straightPath : Tape.straight d.body start span) (hl : 0 < span)
    (hi : i < (runs t).length) (hj : j < (runs t).length)
    (ha' : f.pos t i = ⟨tile,z,start⟩) (hb'' : f.pos t j = ⟨tile,z,start+span⟩) :
    i + span < (runs t).length ∧ Origin.Segment x i ((d.body.drop start).take span) ∧
    ∀ k ≤ span, f.pos t (i+k) = ⟨tile,z,start+k⟩ := by
  have hij : i < j := by
    apply (f.lt hi hj).mp
    rw [ha',hb'']
    exact .inr ⟨rfl,.inr ⟨rfl,Nat.lt_add_of_pos_right hl⟩⟩
  have hia := loc hi
  have hjb := loc hj
  rw [ha'] at hia
  change (x.st i).pc = start at hia
  rw [hb''] at hjb
  change (x.st j).pc = start + span at hjb
  obtain ⟨hle,hpc,hpath⟩ := x.span straightPath hij hj hia (fun k hk => by rw [hjb]; omega)
  refine ⟨lt_of_le_of_lt hle hj,hpath,?_⟩
  intro k hk
  have heq := (loc (show i+k < (runs t).length by omega)).symm.trans (hpc k hk)
  rcases Nat.eq_or_lt_of_le (show i ≤ i+k by omega) with h|h
  · have : k = 0 := by omega
    simpa [this] using ha'
  rcases Nat.eq_or_lt_of_le (show i+k ≤ j by omega) with h'|h'
  · rw [h',hb''] at heq ⊢
    change start + span = _ at heq
    rw [heq]
  have hlo := f.mono (lt_trans h' hj) h
  have hhi := f.mono hj h'
  rw [ha'] at hlo
  rw [hb''] at hhi
  change Point.Lt _ _ at hlo hhi
  generalize f.pos t (i+k) = p at *
  cases p
  simp only [Point.Lt,Point.mk.injEq] at hlo hhi heq ⊢
  omega

theorem visit (hd : decodeKernelText text = .ok d) (tr : Trace d f) (hp : Cut.Page inspect f x rows)
    (he : Cut.Exits d runs t) (hb : Matrix.Soft b t) : ∃ i, Visit b f x i := by
  obtain ⟨v,hv,hex⟩ := he
  obtain ⟨hu,hw⟩ := ends tr hb
  obtain ⟨i,hi,ha⟩ := hu.exit hv hex
  obtain ⟨j,hj,hb'⟩ := hw.exit hv hex
  have ha' : f.pos t i = b.atKey (first (b.z == 0)) := by
    rw [ha]
    by_cases hz : b.z = 0 <;> simp [Block.lane,Block.atKey,Lane.pc,Lane.site,first,hz]
  have hb'' : f.pos t j = b.atKey (first (b.z == 0) + width (b.z == 0)) := by
    rw [hb']
    by_cases hz : b.z = 0 <;> simp [Block.warpP,first,width,Lane.pc,warpPC,hz]
  obtain ⟨before,path,pos⟩ := indexed (x:=x) (f:=f) (tile:=b.tile+1) (z:=b.z)
    (fun hj => location hp hj) (straight hd (b.z == 0)) (by cases (b.z == 0) <;> decide)
    hi hj ha' hb''
  exact ⟨i,before,path,pos⟩

theorem Visit.score {S : Nat → Nat} (v : Visit b f x i) (h : Scores b t f S)
    {j k n : Nat} (hj : j < 4) (hk : k < 32)
    (he : Origin.Gives x i (.tensor (17*j) k) n) : n = S (32*j+k) ∧ n < 2^32 := by
  apply he.tensor_eq
  intro r hr
  apply h j hj k hk _ _ hr
  rw [v.atPos _ (by cases (b.z == 0) <;> simp [width,first,Lane.pc,warpPC] <;> omega)]
  by_cases hz : b.z = 0 <;> simp [Block.lane,Block.atKey,Lane.pc,Lane.site,first,hz]

end Lachesis.FA4.Out.Softmax
