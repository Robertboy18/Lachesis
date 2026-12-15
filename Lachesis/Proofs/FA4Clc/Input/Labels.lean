import Proofs.FA4Clc.Input.Access

/-!
# Reuse and handoffs of the input slots

Within any one slot, equality of the phase identifies the batch.
For K/V the slot number and phase recover the absolute index into
the stream of transfers, including which of the two inputs it is.
-/

namespace Lachesis.FA4Clc.Proof.Input.Batch

open Front
open FA4 (Profile Thread Point)
open FA4.Staging (Source)
open Routing (Site)

variable {ℓ : KLaunch} {w : Work ℓ} {b b' : Batch w} {u v n : Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs} {t : Thread ℓ}

theorem bounds (b : Batch w) : 68608 ≤ b.base ∧ b.base+32768 ≤ 232448 := by
  obtain ⟨_,_,(_|_),_,ok⟩ := b <;>
    simp only [base,Source.valid,FA4.Matrix.qBase,FA4.Matrix.kvBase] at ok ⊢ <;> omega

private theorem same_key {i i' z z' : Nat} (hz : z < 1+w.extra i) (hz' : z' < 1+w.extra i')
    (eq : w.keyStart i+z = w.keyStart i'+z') : i = i' ∧ z = z' := by
  rcases Nat.lt_trichotomy i i' with hi | rfl | hi
  · have := w.earlier_key hi hz
    omega
  · omega
  have := w.earlier_key hi hz'
  omega

private theorem same_slot {a b : Nat}
    (hl : 134144+32768*a ≤ n) (hu : n < 134144+32768*a+32768)
    (hl' : 134144+32768*b ≤ n) (hu' : n < 134144+32768*b+32768) : a = b := by omega

private theorem same_index {a b : Nat} (h : a%3 = b%3) (k : a/3 = b/3) : a = b := by omega

private theorem same_bit {x y : Nat} {a b : Bool} (eq : 2*x+a.toNat = 2*y+b.toNat) :
    x = y ∧ a = b := by
  cases a <;> cases b <;> simp at * <;> omega

private theorem query_slot {a b : Nat}
    (hl : 68608+32768*a ≤ n) (hu : n < 68608+32768*a+32768)
    (hl' : 68608+32768*b ≤ n) (hu' : n < 68608+32768*b+32768) : a = b := by omega

private theorem separate {a b : Nat} (ha : a < 2) (hu : n < 68608+32768*a+32768)
    (hl : 134144+32768*b ≤ n) : False := by omega

theorem overlap (hl : b.base ≤ n) (hu : n < b.base+32768)
    (hl' : b'.base ≤ n) (hu' : n < b'.base+32768) :
    b.full = b'.full ∧ b.empty = b'.empty ∧ (b.phase = b'.phase → b = b') := by
  obtain ⟨i,z,s,_,ok⟩ := b
  obtain ⟨i',z',s',_,ok'⟩ := b'
  cases s <;> cases s' <;>
    simp only [base,full,empty,phase,index,Source.valid,FA4.Site.ring,
      FA4.Matrix.qBase,FA4.Matrix.kvBase] at ok ok' hl hl' hu hu' ⊢
  · rename_i g g'
    obtain rfl := query_slot hl hu hl' hu'
    refine ⟨rfl,rfl,?_⟩
    intro he
    obtain rfl : i = i' := he
    obtain rfl := ok.2
    obtain rfl := ok'.2
    rfl
  · exact (separate ok.1 hu hl').elim
  · exact (separate ok'.1 hu' hl).elim
  rename_i a a'
  have slot := same_slot hl hu hl' hu'
  refine ⟨by rw [slot],by rw [slot],?_⟩
  intro he
  obtain ⟨k,rfl⟩ := same_bit (same_index slot he)
  obtain ⟨rfl,rfl⟩ := same_key ok ok' k
  rfl

theorem load_inj (hu : u < 2) (hv : v < 2) (eq : b.load u = b'.load v) :
    b = b' ∧ u = v := by
  obtain ⟨i,z,s,hi,hs⟩ := b
  obtain ⟨i',z',s',hi',hs'⟩ := b'
  simp only [load,Point.mk.injEq] at eq
  obtain ⟨he,hz,hpc⟩ := eq
  obtain rfl : i = i' := Nat.succ.inj he
  obtain rfl : z = z' := hz
  have same : s = s' ∧ u = v := by
    rcases s with g|(_|_) <;> rcases s' with g'|(_|_) <;>
      by_cases h : z = 0 <;> simp [Source.valid,h] at hs hs' hpc ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨rfl,rfl⟩

theorem guard_lt (b : Batch w) (reuse : Bool) (u : Nat) : b.guard reuse < b.load u := by
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  obtain ⟨_,z,(_|(_|_)),_,ok⟩ := b <;> cases reuse <;>
    by_cases hx : z = 0 <;> simp [guard,load,Source.valid,hx] at ok ⊢ <;> omega

theorem loader (b : Batch w) (home : t.1 = w.home) (warp : t.2.val/32 = 14)
    (won : f.wins t) (hu : u < 2) :
    Site w f t (b.load u) (.load b.full b.phase (u+1)) ∧
    Site w f t (b.guard false) (.wait b.full b.phase) ∧
    Site w f t (b.guard true) (.wait b.empty b.phase) := by
  obtain ⟨i,z,s,hi,ok⟩ := b
  cases s with
  | q g =>
    obtain ⟨hg,rfl⟩ := ok
    obtain ⟨copy,wait⟩ := Routing.query_load home hi warp won hg hu
    refine ⟨copy,?_,wait true⟩
    simpa only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] using! wait false
  | kv a =>
    change z < 1+w.extra i at ok
    obtain ⟨copy,wait⟩ := Routing.ring_load home hi (show z ≤ w.extra i by omega) warp won a hu
    cases a <;> exact ⟨copy,wait false,wait true⟩

theorem engine (b : Batch w) (home : t.1 = w.home) (warp : t.2.val/32 = 12) (won : f.wins t) :
    Site w f t b.await (.wait b.full (b.phase+1)) ∧
    Site w f t b.release (.commit b.empty b.phase) := by
  obtain ⟨i,z,(_|(_|_)),hi,ok⟩ := b
  · exact Routing.query_use home hi warp won ok.1
  · change z < 1+w.extra i at ok
    exact Routing.key_use home hi (show z ≤ w.extra i by omega) warp won
  change z < 1+w.extra i at ok
  exact Routing.value_use home hi (show z ≤ w.extra i by omega) warp won

theorem bracket {x : Block w} {o : Bool} {j : Nat} (reads : b.used x o)
    (warp : t.2.val/32 = 12) (few : j < 8) :
    ∃ p, Matrix.Mark w f t p .after ∧ b.await < p ∧ p < x.mul o j ∧ x.mul o j < b.release := by
  have hz := x.hz
  have hg := x.hg
  rcases reads with ⟨rfl,rfl⟩ | rfl
  · rcases x.halves with half|half
    · refine ⟨_,.start x warp,?_⟩
      change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
      simp [Point.Lt,query,await,release,Block.mul,Paths.mulPC,half]
      (try split_ifs) <;> omega
    refine ⟨_,.query x warp,?_⟩
    change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
    simp [Point.Lt,query,await,release,Block.mul,Paths.mulPC,half]
    (try split_ifs) <;> omega
  cases o
  · by_cases h : x.z = 0
    · refine ⟨_,.start x warp,?_⟩
      change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
      simp [Point.Lt,pair,await,release,Block.mul,Paths.mulPC,h,beq_iff_eq]
      omega
    refine ⟨_,.key x h warp,?_⟩
    change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
    simp [Point.Lt,pair,await,release,Block.mul,Paths.mulPC,h,beq_iff_eq]
    omega
  refine ⟨_,.pv x false warp,?_⟩
  change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
  by_cases last : x.z+1 = 1+w.extra x.tile <;>
    simp [Point.Lt,pair,await,release,Block.mul,Paths.mulPC,Block.afterP,Block.afterKey,last] <;> split_ifs <;> omega

end Lachesis.FA4Clc.Proof.Input.Batch
