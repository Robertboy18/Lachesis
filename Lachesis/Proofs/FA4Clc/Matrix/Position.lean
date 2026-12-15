import Proofs.FA4Clc.Matrix.Table
import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# From a visited row to its key block

At the engine a QK belongs to the current key and a PV belongs to the
preceding key. The correction reads also belong to the preceding key.
The softmax lanes, including their warp barriers, use the current key.
-/

namespace Lachesis.FA4Clc.Proof.Matrix.Table

open Front
open FA4 (Point)
open Paths (listed rowAt Row)

variable {ℓ : KLaunch} {w : Work ℓ} {p : Point} {i z t pc k : Nat} {won : Bool}
  {d : KDecoded}

private theorem current (h : key (rowAt w i z)) :
    i < w.stream.extra + 1 ∧ z < 1+w.extra i := by
  unfold rowAt at h
  split_ifs at h <;> first | contradiction | omega

theorem soft_base (b : Block w) (a m p : Nat) :
    base (rowAt w b.tile b.z) a m p = b.softPC a m p := by
  have ht := Nat.le_of_lt_succ b.ht
  have hz := b.hz
  by_cases z : b.z = 0 <;> by_cases small : b.z ≤ w.masks b.tile <;>
    simp [base,rowAt,ht,z,small,Block.softPC,show b.z ≤ w.extra b.tile by omega]

private theorem engine {o : Bool} (v : Routing.visits w i z)
    (h : pc ∈ product (rowAt w i z) o) :
    ∃ b : Block w, ∃ j, j < 8 ∧ (⟨i+1,z,pc⟩ : Point) = b.mul o j := by
  have picked {b : Bool} {xs : List Nat} (hp : pc ∈ if b then xs else []) :
      b = true ∧ pc ∈ xs := by cases b <;> simp_all
  obtain ⟨active,h⟩ := picked h
  obtain ⟨g,hg,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨j,j8,rfl⟩ := List.mem_map.mp hj
  have hg' : g < 2 := by simp at hg; omega
  rcases v with ⟨hi,hz⟩|⟨rfl,rfl⟩
  · cases o with
    | false =>
      have ok := current (show key (rowAt w i z) from active)
      refine ⟨⟨i,z,g,ok.1,ok.2,hg'⟩,j,List.mem_range.mp j8,?_⟩
      have eq : edge (rowAt w i z) false = (z == 0) := by
        by_cases head : z = 0 <;> simp [edge,rowAt,hi,head,show z ≤ w.extra i by omega]
      simp [Block.mul,eq]
    | true =>
      cases z with
      | zero => simp [rowAt,hi] at active
      | succ z =>
        refine ⟨⟨i,z,g,Nat.lt_succ_of_le hi,by omega,hg'⟩,j,List.mem_range.mp j8,?_⟩
        have eq : edge (rowAt w i (z+1)) true = decide (z+1 = 1+w.extra i) := by
          by_cases last : z+1 = 1+w.extra i
          · simp [edge,rowAt,hi,last]
          simp [edge,rowAt,hi,last,show z+1 ≤ w.extra i by omega]
        simp [Block.mul,eq]
  cases o <;> simp [rowAt,key] at active

def Move (w : Work ℓ) (t : Nat) (p : Point) :=
  ∃ b : Block w, ∃ op j, FA4.Matrix.Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t b.z ∧ p = b.lane op j

private theorem soft (low : t/128 < 2) {x}
    (move : (pc,x) ∈ transfers (rowAt w i z) (t/128)) : Move w t ⟨i+1,z,pc⟩ := by
  simp only [transfers,low,ite_true] at move
  split at move
  case isFalse => contradiction
  rename_i now
  obtain ⟨hi,hz⟩ := current now
  let b : Block w := ⟨i,z,t/128,hi,hz,low⟩
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp move
  have eq := soft_base b
  simp only [b] at eq
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨b,.score,j,⟨hz,low,rfl,List.mem_range.mp hj⟩,by rw [eq]; rfl⟩
  exact ⟨b,.pack,j,⟨hz,low,rfl,List.mem_range.mp hj⟩,by rw [eq]; rfl⟩

private theorem correction (v : Routing.visits w i z) (high : ¬t/128 < 2) {x}
    (move : (pc,x) ∈ transfers (rowAt w i z) (t/128)) : Move w t ⟨i+1,z,pc⟩ := by
  simp only [transfers,high,ite_false] at move
  split at move
  case isFalse => contradiction
  rename_i mid
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp move
  have hg' : g < 2 := by simp at hg; omega
  rcases v with ⟨hi,hz⟩|⟨rfl,rfl⟩
  · cases z with
    | zero => simp [rowAt,hi] at h
    | succ z =>
      let b : Block w := ⟨i,z,g,Nat.lt_succ_of_le hi,by omega,hg'⟩
      by_cases has : z+1 ≤ w.extra i
      · simp only [rowAt,hi,has,ite_true,Nat.succ_ne_zero,ite_false] at h
        obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        have more : z+1 < 1+w.extra i := by omega
        rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact ⟨b,.rescaleLd,j,⟨b.hz,hg',mid,List.mem_range.mp hj,more⟩,rfl⟩
        exact ⟨b,.rescaleSt,j,⟨b.hz,hg',mid,List.mem_range.mp hj,more⟩,rfl⟩
      simp only [rowAt,hi,has,ite_true,Nat.succ_ne_zero,ite_false] at h
      obtain ⟨j,hj,h⟩ := List.mem_map.mp h
      obtain rfl := (Prod.mk.inj h).1
      exact ⟨b,.drain,j,⟨b.hz,hg',mid,List.mem_range.mp hj,
        show z+1 = 1+w.extra i by omega⟩,rfl⟩
  simp [rowAt] at h

private theorem initial : ¬possible .initial t pc := by
  simp [possible,product,key,transfers]

theorem position (hd : decodeKernelText text = .ok d)
    (ht : t < 512) (mem : listed w t won {p with pc := k})
    {g u} (h : d.body[p.pc]? = some (g,u)) (mat : issued u)
    (a : before p.pc ≤ k) (b : k ≤ p.pc) :
    (t/32 = 12 ∧ ∃ b : Block w, ∃ o j, j < 8 ∧ p = b.mul o j) ∨ Move w t p := by
  obtain ⟨_|i,z,pc⟩ := p
  · exact (initial ((row (r := .initial) hd ht List.mem_cons_self mem.2).1 h mat a b)).elim
  obtain ⟨v,hk⟩ := mem
  have valid := (row hd ht (Paths.valid_rows v) hk).1 h mat a b
  unfold possible at valid
  split at valid
  · rename_i warp
    refine .inl ⟨warp,?_⟩
    rcases List.mem_append.mp (List.contains_iff_mem.mp valid) with m|m
    · obtain ⟨b,j,hj,eq⟩ := engine v m
      exact ⟨b,false,j,hj,eq⟩
    obtain ⟨b,j,hj,eq⟩ := engine v m
    exact ⟨b,true,j,hj,eq⟩
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp valid
  have hit := Realizable.Layout.lookup_mem hx
  by_cases low : t/128 < 2
  · exact .inr (soft low hit)
  exact .inr (correction v low hit)

theorem sync (hd : decodeKernelText text = .ok d)
    (ht : t < 512) (mem : listed w t won p) (bar : p.pc ∈ [2681,4095,5048]) :
    ∃ b : Block w, t/128 = b.g ∧ p = b.warpP := by
  obtain ⟨_|i,z,pc⟩ := p
  · exact (Bool.false_ne_true (((row (r := .initial) hd ht List.mem_cons_self mem.2).2.2 bar).1)).elim
  obtain ⟨v,hk⟩ := mem
  obtain ⟨main,hg,hpc⟩ := (row hd ht (Paths.valid_rows v) hk).2.2 bar
  obtain ⟨hi,hz⟩ := current main
  let b : Block w := ⟨i,z,t/128,hi,hz,hg⟩
  refine ⟨b,rfl,?_⟩
  rw [hpc]
  exact congrArg b.atKey (soft_base b _ _ _)

theorem free (hd : decodeKernelText text = .ok d) (ht : t < 512)
    (mem : listed w t won p) (hp : p.pc = 1356) : p = w.drain 1356 := by
  obtain ⟨_|i,z,pc⟩ := p
  · cases (row (r := .initial) hd ht List.mem_cons_self mem.2).2.1 hp
  obtain ⟨v,hk⟩ := mem
  have atEnd := (row hd ht (Paths.valid_rows v) hk).2.1 hp
  rcases v with ⟨hi,_⟩|⟨rfl,rfl⟩
  · simp [rowAt,hi] at atEnd
    split_ifs at atEnd
  exact congrArg (w.drain) hp

end Lachesis.FA4Clc.Proof.Matrix.Table
