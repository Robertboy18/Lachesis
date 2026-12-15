import Model.Syntax

/-!
# The causal scheduler's tile coordinates

K:fa4-clc-causal:251–283. A section consists of up to `minor` head and batch pairs
for every query block. Within a section the pair changes fastest. The final
section may be short, even when it is the only section. The kernel reverses the
query block after this calculation.
-/

namespace Lachesis.FA4Clc

/-- The selected divisor for a full section or the short final one. -/
def width (pairs minor sec : Nat) : Nat := if sec < pairs / minor then minor else max (pairs % minor) 1

def dec (blocks pairs minor idx : Nat) : Nat × Nat :=
  (idx % (minor * blocks) / width pairs minor (idx / (minor * blocks)),
    idx / (minor * blocks) * minor + idx % (minor * blocks) % width pairs minor (idx / (minor * blocks)))

/-- The section a decoded pair lies in, and the index it came from. -/
def enc (blocks pairs minor : Nat) (bp : Nat × Nat) : Nat :=
  bp.2 / minor * (minor * blocks) + (bp.1 * width pairs minor (bp.2 / minor) + bp.2 % minor)

private theorem bounds {stride rows cols i : Nat} (hs : 0 < stride) (hr : 0 < rows) (hi : i < cols*rows) :
    let q := i / (stride*rows)
    let r := i % (stride*rows)
    let w := width cols stride q
    0 < w ∧ w ≤ stride ∧ r < rows*w ∧ q*stride + w ≤ cols := by
  intro q r w
  have hq : q*(stride*rows) + r = i := by
    simpa only [q,r,Nat.mul_comm] using Nat.div_add_mod i (stride*rows)
  have hq' : q*stride < cols := Nat.lt_of_mul_lt_mul_right (by
    rw [Nat.mul_assoc]
    exact (Nat.le.intro hq).trans_lt hi)
  have hp : cols/stride*stride + cols%stride = cols := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod cols stride
  unfold w width
  split
  · rename_i h
    have hl := Nat.mul_le_mul_right stride h
    rw [Nat.succ_mul] at hl
    exact ⟨hs,le_rfl,by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hs hr),by omega⟩
  · rename_i ge
    have eq := Nat.le_antisymm ((Nat.le_div_iff_mul_le hs).mpr hq'.le) (Nat.le_of_not_lt ge)
    rw [← eq] at hp
    have hp' := Nat.mod_lt cols hs
    rw [max_eq_left (show 1 ≤ cols%stride by omega)]
    refine ⟨by omega,hp'.le,?_,hp.le⟩
    have hc := hi
    rw [← hq, ← hp, Nat.add_mul, Nat.mul_assoc] at hc
    rw [Nat.mul_comm]
    exact Nat.lt_of_add_lt_add_left hc

theorem dec_range {blocks pairs minor idx : Nat} (hm : 0 < minor) (hb : 0 < blocks)
    (hi : idx < blocks * pairs) :
    (dec blocks pairs minor idx).1 < blocks ∧ (dec blocks pairs minor idx).2 < pairs := by
  rw [Nat.mul_comm] at hi
  obtain ⟨hw,_,hr,hp⟩ := bounds hm hb hi
  exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr hr,(Nat.add_lt_add_left (Nat.mod_lt _ hw) _).trans_le hp⟩

theorem enc_dec {blocks pairs minor : Nat} (hm : 0 < minor) (idx : Nat) :
    enc blocks pairs minor (dec blocks pairs minor idx) = idx := by
  have hdm := Nat.div_add_mod idx (minor * blocks)
  have hw0 : 0 < width pairs minor (idx / (minor * blocks)) := by unfold width; split <;> omega
  have hwm : width pairs minor (idx / (minor * blocks)) ≤ minor := by
    unfold width; split
    · exact le_rfl
    · have := Nat.mod_lt pairs hm; omega
  unfold enc dec
  dsimp only
  generalize idx / (minor * blocks) = sec at *
  generalize idx % (minor * blocks) = off at *
  generalize hW : width pairs minor sec = w at *
  have hlt := Nat.mod_lt off hw0
  have e1 : (sec * minor + off % w) / minor = sec := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega)]; simp
  have e2 : (sec * minor + off % w) % minor = off % w := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, hW]
  rw [Nat.mul_comm (off / w), Nat.div_add_mod, Nat.mul_comm sec]
  exact hdm

/-- **No two indices below the tiles decode to one block and pair**, for every size (`sections`' sufficiency). -/
theorem dec_inj {blocks pairs minor i j : Nat} (hm : 0 < minor)
    (h : dec blocks pairs minor i = dec blocks pairs minor j) : i = j := by
  rw [← enc_dec hm i, ← enc_dec hm j, h]

/-- The pair splits into a distinct batch and head below their counts (`divmod` by the heads, parameter 18). -/
theorem pair_split {heads batches pair pair' : Nat} (hh : 0 < heads) (hp : pair < heads * batches) :
    pair / heads < batches ∧ pair % heads < heads ∧
      (pair / heads = pair' / heads → pair % heads = pair' % heads → pair = pair') := by
  refine ⟨?_, Nat.mod_lt _ hh, fun e1 e2 => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hh,Nat.mul_comm]; exact hp
  · rw [← Nat.div_add_mod pair heads, ← Nat.div_add_mod pair' heads, e1, e2]


/-- The signed comparison can disagree at 2^31 full groups. Then
the stride is one, so both possible divisors are one. -/
theorem signed_width {stride cols q : Nat} (hs : 0 < stride) (hc : cols ≤ 2^31) (hq : q < 2^31) :
    (if toInt 32 q < toInt 32 (cols / stride) then stride else max (cols % stride) 1) =
      width cols stride q := by
  have hb := (Nat.div_le_self cols stride).trans hc
  by_cases ht : cols / stride < 2^31
  · have small {n} (hn : n < 2^31) : toInt 32 n = (n : Int) := by
      rw [toInt, Nat.mod_eq_of_lt (show n < 2^32 by omega), ite_eq_left hn]
    rw [small hq, small ht]
    simp only [width, Int.ofNat_lt]
  have hn : stride = 1 := by
    by_contra hn
    have h2 : 2 ≤ stride := by omega
    have hle := (Nat.mul_le_mul_left (cols/stride) h2).trans (Nat.div_mul_le_self cols stride)
    omega
  subst stride
  simp [width,show cols % 1 = 0 by omega]


#print axioms dec_range
#print axioms dec_inj
#print axioms pair_split
#print axioms signed_width

end Lachesis.FA4Clc
