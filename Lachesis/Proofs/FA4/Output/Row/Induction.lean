import Proofs.FA4.Output.Row.Accumulate
import Proofs.FA4.Output.Row.Block

/-!
# Online reduction over any number of blocks

The visited keys occupy the interval starting at b of length 128*z,
padded with zero probability above n. Each step prepends 128 keys.
The induction compares this prefix at *any* later reference reached
by a valid transport. No list of moves or per-key path is required.
-/

namespace Lachesis.FA4.Out.Online

open Finset (range)

/-- The numerical conditions at block boundaries. Parameters s and r
include the scale. C is the actual incoming accumulator of the PV chain.
When there is no rescale its error is zero. -/
inductive Steps (δ : Precision) (n : Nat) (s v : Nat → ℝ) (κ M : ℝ) : Nat → Nat → ℝ → ℝ → ℝ → Prop
  /-- Until a retained key is reached the whole visited interval has zero mass.
  A new reference can then be chosen without affecting either accumulator. -/
  | empty {z b : Nat} (hn : n ≤ b) (r : ℝ) : Steps δ n s v κ M z b r 0 0
  | step {z b : Nat} {r l o r' l' o' a C : ℝ} {P p : Nat → ℝ}
      (prev : Steps δ n s v κ M z (b+128) r l o)
      (move : Move (r'-r) a) (prob : Probabilities δ n b s r' κ P p)
      (nonneg : 0 ≤ l')
      (sum : |l'-(a*l+∑ k ∈ range 128, P k)| ≤ 21/2^24*(a*l+∑ k ∈ range 128, P k) + 1/2^138)
      (rescale : |C-a*o| ≤ |a*o|/2^24 + 1/2^150)
      (size : |o'| ≤ |C|+∑ k ∈ range 128, p k*|v (b+k)|)
      (pv : |o'-(C+∑ k ∈ range 128, p k*v (b+k))| ≤
        80/2^24*(|C|+∑ k ∈ range 128, p k*|v (b+k)|) +
        min (δ.absolute*(∑ k ∈ range 128, p k)/2^10) ((∑ k ∈ range 128, p k*|v (b+k)|)/2^11) + 8/2^25*M) :
      Steps δ n s v κ M (z+1) b r' l' o'

variable {δ : Precision} {z n b : Nat} {s v P p : Nat → ℝ} {r r' κ M W N U a l o : ℝ}

/-- Error at the final reference after a further advance D with
rescale product ρ. The additive tail is charged once per input. -/
def Compared (n : Nat) (s v : Nat → ℝ) (κ M : ℝ) (z b : Nat) (r W N U : ℝ) : Prop :=
  ∀ {D ρ}, Transport D ρ →
    let Z := ∑ k ∈ range (128*z), mass n s (r+D) (b+k)
    let X := ∑ k ∈ range (128*z), mass n s (r+D) (b+k)*|v (b+k)|
    let ε := 0.000106+0.0000035*κ
    |ρ*W - Z| ≤ ε*Z + (128*z:ℝ)/2^50 ∧
    |ρ*N - ∑ k ∈ range (128*z), mass n s (r+D) (b+k)*v (b+k)| ≤ ε*X + (128*z:ℝ)/2^50*M ∧
    |ρ*U - X| ≤ ε*X + (128*z:ℝ)/2^50*M

private theorem Compared.step (h : Compared n s v κ M z (b+128) r W N U)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M)
    (g : Move (r'-r) a) (hp : Probabilities δ n b s r' κ P p) :
    Compared n s v κ M (z+1) b r' (a*W+∑ k ∈ range 128, P k)
      (a*N+∑ k ∈ range 128, P k*v (b+k)) (a*U+∑ k ∈ range 128, P k*|v (b+k)|) := by
  intro D ρ ht
  obtain ⟨hW,hN,hU⟩ := h (ht.prepend g)
  rw [show r+(r'-r+D) = r'+D by ring] at hW hN hU
  have hP := hp.compare hk hu ht (v := fun _ => 1) zero_le_one (by simp)
  have hV := hp.compare hk hu ht hm hv
  have hX := hp.compare hk hu ht hm (v := fun j => |v j|) (by simpa only [abs_abs] using hv)
  simp only [abs_one,mul_one] at hP
  simp only [abs_abs] at hX
  dsimp only
  rw [show 128*(z+1) = 128+128*z by omega]
  simp only [Finset.sum_range_add,← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rw [abs_le] at hW hP ⊢
    constructor <;> linarith only [hW.1,hW.2,hP.1,hP.2]
  · rw [abs_le] at hN hV ⊢
    constructor <;> linarith only [hN.1,hN.2,hV.1,hV.2]
  · rw [abs_le] at hU hX ⊢
    constructor <;> linarith only [hU.1,hU.2,hX.1,hX.2]

theorem Steps.invariant (h : Steps δ n s v κ M z b r l o) (hz : z ≤ 8192)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    ∃ W N U, Acc δ z M W N U l o ∧ W ≤ 257*128*z ∧ Compared n s v κ M z b r W N U := by
  induction h with
  | @empty z b hn r =>
    refine ⟨0,0,0,Acc.zero δ (Nat.cast_nonneg _) hm,by positivity,?_⟩
    intro D ρ _
    have hzero (k : Nat) : mass n s (r+D) (b+k) = 0 := ite_eq_right (by omega)
    simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,sub_self,abs_zero,zero_add]
    exact ⟨by positivity,by positivity,by positivity⟩
  | @step z b r l o r' l' o' a C P p _ g hp hl' hl hc hs hq ih =>
    obtain ⟨W,N,U,hh,hw,h⟩ := ih (by omega)
    obtain ⟨hp₀,hp₁,ht⟩ := hp.total
    obtain ⟨hv₀,hx⟩ := hp.magnitude hm hv
    rw [Nat.cast_add,Nat.cast_one]
    have hz' : (z:ℝ)+1 ≤ 8192 := by exact_mod_cast hz
    refine ⟨_,_,_,hh.step (Nat.cast_nonneg _) hz' hm g.nonneg g.le hp₀ hv₀ ht hx
      (hp.weighted_rounding hm hv) hl' hl hc hs hq,?_,h.step hk hu hm hv g hp⟩
    linarith only [hw,hp₁,mul_le_of_le_one_left hh.weight g.le]

/-- Sufficient range to apply all single-precision operations of the
next block, including the PV accumulator rescale. -/
theorem Steps.bounds (h : Steps δ n s v κ M z b r l o) (hz : z ≤ 8192)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hm' : M ≤ 2^15)
    (hv : ∀ j < n, |v j| ≤ M) :
    0 ≤ l ∧ l ≤ 2^29 ∧ |o| ≤ 2^45 := by
  obtain ⟨W,N,U,hh,hw,-⟩ := h.invariant hz hk hu hm hv
  have hz' : (z:ℝ) ≤ 8192 := by exact_mod_cast hz
  have hw' : W ≤ 257*2^20 := by linarith only [hz',hw]
  have hW := hh.weight
  refine ⟨hh.nonneg,?_,?_⟩
  · linarith only [(abs_le.mp hh.sum).2,hw',hz',mul_le_mul_of_nonneg_right hz' hW]
  · have hU := hh.mass.2.trans (mul_le_mul hw' hm' hm (by positivity))
    have hu := hh.mass.1
    have hδ := δ.upper
    have hδ₀ := (show (0:ℝ) ≤ 1/2^11 by norm_num).trans δ.lower
    refine hh.size.trans (le_trans ?_
      (by norm_num : (1+1/2^8+2*8192/2^24)*(257*2^20*(2:ℝ)^15) +
        65*8192/2^24*2^15 + 8192/2^149 ≤ 2^45))
    gcongr

#print axioms Steps.invariant
#print axioms Steps.bounds

end Lachesis.FA4.Out.Online
