import Proofs.Kit.Value.Dot.Products
import Model.Syntax

/-! # Error and finiteness for Blackwell half-precision dot products

Sixteen finite half products have total absolute magnitude at most `16 * (2^16)^2 = 2^36`. Neither truncation in the shared exponent window nor rounding the sum toward zero increases this bound. Even `2^90` such chunks starting at zero stay at or below `2^126`, safely in the finite range of the `.f32` accumulator.
-/

namespace Lachesis.Numerics

open Lachesis.Float (f16 f32 Term)

theorem dot_zero : (f32.ex false 0).fin = true ∧
    |((f32.ex false 0).toRat : ℝ)| ≤ ((0 : Nat) : ℝ)*2^36 := by
  rw [show f32.ex false 0 = Float.Ex.num false 0 1 (-149) from rfl]
  simp [Float.Ex.toRat,Float.Ex.fin]

private theorem products (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, (f16.ex false p.1).fin = true ∧ (f16.ex false p.2).fin = true) :
    let ys := xs.map fun p => ((f16.ex false p.1).toRat : ℝ) * ((f16.ex false p.2).toRat : ℝ)
    ∃ ps, (xs.mapM fun (u,v) => do pure ((← f16.decode u).mul (← f16.decode v))) = some ps ∧
      (ps.map fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)) = ys ∧
      (ys.map abs).sum ≤ (xs.length : ℝ) * 2^32 ∧
      ∀ t ∈ ps, ∃ p ∈ xs, ∃ u v, f16.decode p.1 = some u ∧ f16.decode p.2 = some v ∧ t = u.mul v := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy⟩ := h (x,y) (List.mem_cons_self ..)
    obtain ⟨u,hu⟩ := Float.Fmt.decode_fin hx
    obtain ⟨v,hv⟩ := Float.Fmt.decode_fin hy
    obtain ⟨ps,hps,he,hbound,ht⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨u.mul v :: ps,?_,?_,?_,?_⟩
    · rw [List.mapM_cons,hps]
      simp only [hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · simp only [List.map_cons,he,List.cons.injEq,and_true,Float.Fmt.signed_decode hu,
        Float.Fmt.signed_decode hv,Term.mul,Int.cast_mul,Nat.cast_add]
      rw [show u.exp+v.exp-(u.frac+v.frac : ℤ) = (u.exp-u.frac)+(v.exp-v.frac) by omega,
        zpow_add₀ two_ne_zero,mul_mul_mul_comm]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,abs_mul,
        (Float.Fmt.abs_decode hu).2,(Float.Fmt.abs_decode hv).2]
      linarith only [hbound,mul_le_mul (Float.f16_abs hu) (Float.f16_abs hv)
        (by positivity) (by positivity)]
    · intro t h'
      rcases List.mem_cons.mp h' with rfl|h'
      · exact ⟨(x,y),List.mem_cons_self ..,u,v,hu,hv,rfl⟩
      obtain ⟨p,hp,hh⟩ := ht t h'
      exact ⟨p,List.mem_cons_of_mem _ hp,hh⟩

private theorem pair_place {x y : Nat} {u v : Term} {B : ℝ}
    (hu : f16.decode x = some u) (hv : f16.decode y = some v)
    (h : let a := ((f16.ex false x).toRat : ℝ)
         let b := ((f16.ex false y).toRat : ℝ)
         a ≠ 0 → b ≠ 0 → max |a| (1/2^14) * max |b| (1/2^14) ≤ B) :
    (u.mul v).frac = 20 ∧ -28 ≤ (u.mul v).exp ∧
      ((u.mul v).sig ≠ 0 → (2:ℝ) ^ (u.mul v).exp ≤ B) := by
  obtain ⟨hf,hx,ha⟩ := Float.Fmt.decode_place hu
  obtain ⟨hg,hy,hb⟩ := Float.Fmt.decode_place hv
  change u.frac = 10 at hf
  change v.frac = 10 at hg
  change -14 ≤ u.exp at hx
  change -14 ≤ v.exp at hy
  rw [show f16.exponentBias = 15 from rfl,
    show (2:ℝ) ^ (1 - ((15:Nat):ℤ)) = 1/2^14 by norm_num] at ha hb
  simp only [Term.mul]
  refine ⟨by omega,by omega,fun hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [zpow_add₀ two_ne_zero]
  refine (mul_le_mul ha hb (by positivity) (by positivity)).trans (h ?_ ?_)
  · rw [Float.Fmt.signed_decode hu]
    exact mul_ne_zero (by exact_mod_cast h₁) (by positivity)
  · rw [Float.Fmt.signed_decode hv]
    exact mul_ne_zero (by exact_mod_cast h₂) (by positivity)

/-- One Blackwell half dot product with incoming accumulator c. The
absolute sum bounds the result. For error, B also bounds each active
raw place, allowing the caller to choose a charge for subnormals. -/
theorem dot_error {a b : { xs : List Nat // xs.length = 16 }} {c : Nat}
    (ha : ∀ w ∈ a.val, (f16.ex false w).fin = true)
    (hb : ∀ w ∈ b.val, (f16.ex false w).fin = true)
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ 2^126) :
    let xs := a.val.zip b.val
    let ys := xs.map fun p => ((f16.ex false p.1).toRat : ℝ) * ((f16.ex false p.2).toRat : ℝ)
    let C := ((f32.ex false c).toRat : ℝ)
    ∃ d, dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ blackwell a b c = some d ∧
      (f32.ex false d).fin = true ∧ (ys.map abs).sum ≤ 2^36 ∧
      |((f32.ex false d).toRat : ℝ)| ≤ |C| + (ys.map abs).sum ∧
      ∀ B : ℝ, |C| ≤ B → (∀ p ∈ xs,
         let x := ((f16.ex false p.1).toRat : ℝ)
         let y := ((f16.ex false p.2).toRat : ℝ)
         x ≠ 0 → y ≠ 0 → max |x| (1/2^14) * max |y| (1/2^14) ≤ B) →
        |((f32.ex false d).toRat : ℝ) - (C + ys.sum)| ≤
          16 * B / 2^25 + (|C| + (ys.map abs).sum) / 2^23 := by
  intro xs ys C
  obtain ⟨ps,hps,hy,hbound,hprod⟩ := products (a.val.zip b.val) fun p hp =>
    ⟨ha _ (List.of_mem_zip hp).1,hb _ (List.of_mem_zip hp).2⟩
  have hlen := congrArg List.length hy
  rw [List.length_map,List.length_map,List.length_zip,a.property,b.property,min_self] at hlen
  rw [List.length_zip,a.property,b.property,min_self] at hbound
  have hbound' : (ys.map abs).sum ≤ 2^36 := hbound.trans_eq (by norm_num)
  obtain ⟨t,ht⟩ := Float.Fmt.decode_fin hc.1
  have hsum := fused_abs 25 (-133) (t::ps)
  generalize he : fused 25 (-133) (t::ps) = z at hsum
  obtain ⟨s,q⟩ := z
  have ha' : (ps.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)) = ys.map abs := by
    unfold ys xs
    rw [← hy,List.map_map]
    apply List.map_congr_left
    intro u _
    simp [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ (u.exp - u.frac : ℤ))]
  simp only [List.map_cons,List.sum_cons,← (Float.Fmt.abs_decode ht).2,ha'] at hsum
  have hm : (s.natAbs : ℝ)*2^q ≤ |C| + (ys.map abs).sum := hsum
  obtain ⟨d,hd,hfin,hd',hr⟩ := roundD_error
    (hm.trans_lt (by unfold C; linarith only [hc.2,hbound']))
  refine ⟨d,?_,hfin,hbound',hd'.trans hm,?_⟩
  · simp only [dot,hps]
    simp only [blackwell,show f16.bits = 16 from rfl,Option.bind_eq_bind,Option.bind_some,
      show (8*32/16 : Nat) = 16 from rfl,show (16+16-1)/16 = (1 : Nat) from rfl,
      List.range_one,List.map_cons,List.map_nil,zero_mul,List.drop_zero,List.take_of_length_le hlen.le,
      List.foldlM_cons,List.foldlM_nil,addChunk,ht,show f32 ≠ f16 by decide,↓reduceIte,he,hd,Option.pure_def]
  intro B hc' hB
  have hh := half_align (ps:=ps) ht hc' fun y hy => by
    obtain ⟨p,hp,u,v,hu,hv,rfl⟩ := hprod y hy
    exact pair_place hu hv (hB p hp)
  rw [he] at hh
  obtain ⟨hgrid,herr⟩ := hh
  rw [hlen,hy,Nat.cast_ofNat] at herr
  rw [add_comm (16*B/2^25)]
  exact (abs_sub_le _ ((s:ℝ)*2^q) _).trans (add_le_add
    ((hr fun _ => hgrid).trans (div_le_div_of_nonneg_right hm (by positivity))) herr)

/-- Every finite half array pair determines a unique next finite accumulator through D15. The bound counts prior chunks, independently of the kernel's reduction length. -/
theorem dot_finite {a b : { xs : List Nat // xs.length = 16 }} {c j : Nat}
    (ha : ∀ w ∈ a.val, (f16.ex false w).fin = true)
    (hb : ∀ w ∈ b.val, (f16.ex false w).fin = true)
    (hj : j < 2^90)
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ (j : ℝ)*2^36) :
    ∃ d, dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ blackwell a b c = some d ∧
      (f32.ex false d).fin = true ∧ |((f32.ex false d).toRat : ℝ)| ≤ ((j+1 : Nat) : ℝ)*2^36 := by
  have hj' : (j:ℝ) < 2^90 := by exact_mod_cast hj
  obtain ⟨d,hd,hf,hs,hm,_⟩ := dot_error ha hb ⟨hc.1,hc.2.trans (by linarith)⟩
  refine ⟨d,hd,hf,hm.trans ?_⟩
  push_cast
  linarith only [hc.2,hs]

#print axioms dot_zero
#print axioms dot_error
#print axioms dot_finite

end Lachesis.Numerics
