import Proofs.FA4.Output.Block.Stream

/-!
# The first retained maximum

A leading block can have no active key. The saved word then stays at
minus infinity while the bias is formed from zero. On the first active
block the previous word can still be minus infinity. The repeated
path then takes the new peak and computes a zero correction factor.
-/

namespace Lachesis.FA4.Out

open Lachesis.Float (f32)

namespace Softmax

private theorem negInf_delta {c m d x : Nat} (hc : (f32.ex false c).pos = true)
    (hf : (f32.ex false m).fin = true)
    (hd : (single .sub).gives [0xff800000,m] d)
    (hx : (single .mul).gives [c,d] x) : x = 0xff800000 := by
  have h : d = 0xff800000 := by
    apply Float.f32_scalar hd
    simp only [List.map_cons,List.map_nil,show f32.ex false 0xff800000 = .inf true from rfl]
    cases he : f32.ex false m <;> rw [he] at hf <;> first | contradiction | rfl
  subst d
  apply Float.f32_scalar hx
  simp only [List.map_cons,List.map_nil,show f32.ex false 0xff800000 = .inf true from rfl]
  cases he : f32.ex false c with
  | num sign n den q =>
    rw [he] at hc
    cases sign <;> cases n <;> first | contradiction | rfl
  | _ => rw [he] at hc; contradiction

theorem Center.initial {p : Bool} {c old m a n : Nat} {X : Nat → Nat}
    (h : Center p c X old m a n) (ho : old = 0xff800000)
    (hc : (f32.ex false c).pos = true) (hs : ∀ k < 128, Float.MaxInput (X k)) :
    Peak p old X m ∧ (a = 0x3f800000 ∨ a = 0) ∧
    ∃ u, (single .mul).gives [c,sanitize AluOp.apply id m] u ∧ (single .sub).gives [0,u] n := by
  subst old
  obtain ⟨peak,ref,u,hp,hsel,hm,hn⟩ := h
  split at hsel
  · obtain ⟨-,rfl,rfl,rfl⟩ := hsel
    exact ⟨hp,.inl rfl,u,hm,hn⟩
  obtain ⟨diff,delta,w,hd,hx,he,rfl,rfl,rfl⟩ := hsel
  have hf : (f32.ex false (sanitize AluOp.apply id peak)).fin = true := by
    have ht : (f32.ex false peak).fin = true ∨ peak = 0xff800000 := by
      rcases (hp.source hs (fun _ => ⟨by decide,.inr rfl⟩)).1 with ⟨-,h⟩|⟨k,hk,h⟩
      · exact .inr h
      · rw [h]; exact (hs k hk).2
    rcases ht with hf|rfl
    · rwa [sanitize_eq hf]
    · rfl
  have hdelta := negInf_delta hc hf hd hx
  subst delta
  have hw := he.ex2_masked rfl
  subst w
  exact ⟨hp,.inr rfl,u,hm,hn⟩

end Softmax

namespace Online

open Softmax (Mask Center Pair single)

variable {a : Column} {z o : Nat} {s : Row} {W : Nat → Prop} {X : Nat → Nat}

structure Pivot (a : Column) (z : Nat) (s : Row) : Prop where
  active : a.start z < a.n → Reference a s.m
  empty : a.n ≤ a.start z → s.m = 0xff800000
  factor : (f32.ex false s.factor).fin = true ∧ 0 ≤ val f32 s.factor ∧ val f32 s.factor ≤ 1
  move : a.start z + 128 < a.n → Move (a.scaled s.m-a.scaled s.old) (val f32 s.factor)
  gap : ∀ k < 128, a.start z+k < a.n → a.scaled (s.S k)-a.scaled s.m ≤ 8.0001
  bounded : |a.scaled s.m| ≤ a.κ
  bias : s.offset < 2^32 ∧ (f32.ex false s.offset).fin = true ∧
    |val f32 s.offset + a.scaled s.m| ≤ a.κ/2^24+1/2^150

private theorem Frame.source (h : Frame a z s W) {k : Nat}
    (hk : k < 128) (hj : a.start z+k < a.n) (he : s.m = s.S k) : Reference a s.m := by
  rw [he]
  obtain ⟨hw,hf,hb⟩ := h.words k hk
  obtain ⟨hu,hq⟩ := h.scores k hk hj
  exact ⟨hw,hf,hb,hu,_,hj,hq⟩

theorem Frame.pivot (h : Frame a z s W)
    (mask : Mask a.n (a.start z) s.S X)
    (center : Center (z == 0) a.scale X s.old s.m s.factor s.offset)
    (prev : Boundary a z (a.start z+128) s.old s.prev o)
    (first : z = 0 → a.n ≤ a.start z + 128) : Pivot a z s := by
  have words (k) (hk : k < 128) := And.intro (h.words k hk).1 (h.words k hk).2.1
  rcases lt_or_ge (a.start z+128) a.n with active|empty
  · have hz : z ≠ 0 := fun e => active.not_ge (first e)
    have hr := (prev.active active).1
    have act : a.start z < a.n := by omega
    obtain ⟨-,src,-,u,hx,hy⟩ := center.saved mask act words (fun _ => ⟨hr.width,hr.finite⟩)
    have hm : Reference a s.m := by
      rcases src with ⟨-,eq⟩|⟨k,hk,hj,eq⟩
      · rw [eq]; exact hr
      exact h.source hk hj eq
    obtain ⟨hf,hg,hgap⟩ := center.move mask act a.positive h.words
      (fun k hk hj => (h.scores k hk hj).1.trans a.budget.2)
      (fun _ => ⟨hr.width,hr.finite,hr.raw,hr.bound.trans a.budget.2⟩)
    rw [ite_eq_right hz] at hg
    exact ⟨fun _ => hm,fun e => (act.not_ge e).elim,⟨hf,hg.nonneg,hg.le⟩,fun _ => hg,hgap,
      hm.bound,Softmax.bias_error a.positive hx hy hm.finite hm.bound a.budget.2⟩
  obtain ⟨ho,-⟩ := prev.empty empty
  have inputs (k) (hk : k < 128) : Float.MaxInput (X k) := by
    rw [mask k hk]
    split
    · exact ⟨(words k hk).1,.inl (words k hk).2⟩
    exact ⟨by decide,.inr rfl⟩
  obtain ⟨peak,ha,u,hx,hy⟩ := center.initial ho a.positive inputs
  have factor : (f32.ex false s.factor).fin = true ∧
      0 ≤ val f32 s.factor ∧ val f32 s.factor ≤ 1 := by
    rcases ha with ha|ha <;> rw [ha]
    · exact ⟨rfl,zero_le_one.trans Float.f32_one.ge,Float.f32_one.le⟩
    · exact ⟨rfl,Float.f32_zero.ge,Float.f32_zero.le.trans zero_le_one⟩
  have noMove (ht : a.start z + 128 < a.n) : Move
    (a.scaled s.m-a.scaled s.old) (val f32 s.factor) := (ht.not_ge empty).elim
  rcases lt_or_ge (a.start z) a.n with act|none
  · have ho' : Float.MaxInput s.old := by rw [ho]; exact ⟨by decide,.inr rfl⟩
    obtain ⟨src,hmax,-,hsan⟩ := peak.maximum mask act words (fun _ => ho')
    have hm : Reference a s.m := by
      rcases src with ⟨-,eq⟩|⟨k,hk,hj,eq⟩
      · have he := (peak.source inputs (fun _ => ho')).2.1 0 (by decide)
        rw [mask 0 (by decide),ite_eq_left (by omega : a.start z+0 < a.n),eq,ho] at he
        have := (he (words 0 (by decide)).2).1
        contradiction
      exact h.source hk hj eq
    rw [hsan] at hx
    refine ⟨fun _ => hm,fun e => (act.not_ge e).elim,factor,noMove,?_,hm.bound,
      Softmax.bias_error a.positive hx hy hm.finite hm.bound a.budget.2⟩
    intro k hk hj
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hmax k hk hj)
      (Float.f32_pos a.positive).2.le)).trans (by norm_num)
  · have hm : s.m = 0xff800000 := by
      rcases (peak.source inputs (fun _ => ⟨by rw [ho]; decide,.inr ho⟩)).1 with ⟨-,he⟩|⟨k,hk,he⟩
      · exact he.trans ho
      rw [he,mask k hk,ite_eq_right (by omega : ¬a.start z+k < a.n)]
    have hh : a.scaled s.m = val f32 a.scale * val f32 0 := by
      unfold Column.scaled
      rw [hm,show val f32 0 = 0 from Float.f32_zero]
      simp [val,show f32.ex false 0xff800000 = .inf true from rfl,Float.Ex.toRat]
    have hzero : |val f32 a.scale * val f32 0| ≤ a.κ := by
      rw [show val f32 0 = 0 from Float.f32_zero,mul_zero,abs_zero]; exact a.budget.1
    rw [hm,show Softmax.sanitize AluOp.apply id 0xff800000 = 0 from rfl] at hx
    refine ⟨fun ht => (ht.not_ge none).elim,fun _ => hm,factor,noMove,fun _ _ hk => by omega,?_,?_⟩
    · rw [hh]; exact hzero
    · rw [hh]; exact Softmax.bias_error a.positive hx hy rfl hzero a.budget.2

#print axioms Frame.pivot

end Online
end Lachesis.FA4.Out
