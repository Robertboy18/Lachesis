import Proofs.FA4.Invariance.Track

/-!
# Bitwise agreement at a fixed exponential site

Compare the same lane across two runs. The lane's position determines
whether it uses the polynomial or the hardware exponential. On the
polynomial path the integer exponent splice consumes actual bits.
On the hardware path those bits are the argument to the shared function.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Softmax

set_option maxRecDepth 4096 in
theorem cubic {u u' p q p' q' i : Nat}
    (h : Expand u p q) (h' : Expand u' p' q') (hi : i < 2)
    (eq : element u i = element u' i)
    (hf : (f32.ex false (element u i)).fin = true) (hu : val f32 (element u i) ≤ 9) :
    (if i = 0 then p else q) = (if i = 0 then p' else q') := by
  obtain ⟨l,r,e,f,a,b,y,hl,hr,he,hf',ha,hb,hy,hw⟩ := h.lane hi
  obtain ⟨l',r',e',f',a',b',y',hl₁,hr₁,he₁,hf₁,ha₁,hb₁,hy₁,hw₁⟩ := h'.lane hi
  obtain ⟨hl',hv⟩ := clip_value (element_lt _ _) hf hl
  have hlo : -127 ≤ val f32 l := by rw [hv]; exact le_max_right _ _
  have hhi : val f32 l ≤ 9 := by rw [hv]; exact max_le hu (by norm_num)
  have hc : val f32 0x4b400000 = 12582912 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0x4b400000 = .num false 12582912 1 0 from rfl]
  have rf := (Float.f32_add_rm_floor hr hl' rfl
    (by change _ ≤ val f32 l + val f32 0x4b400000; linarith only [hc,hlo])
    (by change val f32 l + val f32 0x4b400000 < _; linarith only [hc,hhi])).2.1
  obtain ⟨_,-,-,-,hfin,_,hlow,hhigh,-,herr⟩ := Cubic.reduction hl' hlo hhi hr he hf'
  have yf := (Cubic.horner hlow hhigh.le (AluOp.gives_f32_lt hf') hfin herr ha hb hy).1
  rw [← eq] at hl₁
  have el := finite hl hl₁ rfl hl'
  subst l'
  have er := finite hr hr₁ rfl rf
  subst r'
  have ee := decoded he he₁ rfl
  have ef := decoded hf' hf₁ (by simp only [List.map_cons,List.map_nil,ee])
  have ea := decoded ha ha₁ (by simp only [List.map_cons,List.map_nil,ef])
  have eb := decoded hb hb₁ (by simp only [List.map_cons,List.map_nil,ea,ef])
  have ey := finite hy hy₁ (by simp only [List.map_cons,List.map_nil,eb,ef]) yf
  rw [hw,hw₁,ey]

namespace Track

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {φ : Nat → List Nat → Nat} {i h b j : Nat}

theorem prob (a : Track d φ G i h b) (hj : j < 128) :
    (f32.ex false (a.s.P32 j)).fin = true ∧ 0 ≤ val f32 (a.s.P32 j) ∧
      val f32 (a.s.P32 j) ≤ 257 ∧ (¬128*(keys ℓ-1-a.B.z)+j < seqK ℓ → a.s.P32 j = 0) := by
  obtain ⟨_,_,-,soft⟩ := a.inv.softmax
  obtain ⟨-,-,hg,hr,hn⟩ := a.inv.centered a.H a.hv a.page rfl a.hi le_rfl a.budget
  have hs := a.hv.scaled_score rfl a.hi a.budget (a.inv.scores.dot j hj).1
  obtain ⟨hf,hlo,hhi,hp⟩ := Softmax.probability (P:=a.s.P32)
    (s:=scale ℓ * Out.score f16 ℓ d i (128*(keys ℓ-1-a.B.z)+j)
      (head ℓ (work ℓ a.t.1 a.B.tile)) (batch ℓ (work ℓ a.t.1 a.B.tile)))
    (Nat.mod_lt _ (by decide : 0 < 256^4)) a.hv.scale a.mask (fun k hk => (soft.p32 k hk).1)
    (fun _ => a.inv.scores.words) hn (a.hv.budget a.budget) le_rfl hr hj
    (fun hl => ⟨(hs hl).1,(hs hl).2,hg j hj hl⟩)
  refine ⟨hf,hlo,hhi,fun h => ?_⟩
  rwa [ite_eq_right h] at hp

theorem exponential (a : Track d φ G i h b) (hj : j < 128)
    (hl : 128*(keys ℓ-1-a.B.z)+j < seqK ℓ) :
    ∃ u, (single .fma).gives [a.X j,arg ℓ 9 0 4,a.s.offset] (element u (j%2)) ∧
      (f32.ex false (element u (j%2))).fin = true ∧ val f32 (element u (j%2)) ≤ 9 ∧
      if emulated (j/2) then
        Expand u (a.s.P32 (2*(j/2))) (a.s.P32 (2*(j/2)+1))
      else a.s.P32 j = φ (expPC d (a.B.z == 0) (j/2) (j%2)) [element u (j%2)] := by
  obtain ⟨_,_,v,soft⟩ := a.inv.softmax
  obtain ⟨-,-,hg,hr,hn⟩ := a.inv.centered a.H a.hv a.page rfl a.hi le_rfl a.budget
  have hx (k) (hk : k < 128) : a.X k < 2^32 := by
    rw [a.mask _ hk]
    split
    · exact (a.inv.scores.words hk).1
    · decide
  have hk : j/2 < 64 := by omega
  have projection {u : Nat} (hf : (packed .fma).gives
      [cat 32 (a.X (2*(j/2)+1)) (a.X (2*(j/2))),dup (arg ℓ 9 0 4),dup a.s.offset] u) :
      (single .fma).gives [a.X j,arg ℓ 9 0 4,a.s.offset] (element u (j%2)) ∧
      (f32.ex false (element u (j%2))).fin = true ∧ val f32 (element u (j%2)) ≤ 9 := by
    have ha := argument_lane hf (by omega : j%2 < 2)
      (Nat.mod_lt _ (by decide : 0 < 256^4)) hn.1 hx hk
    rw [Nat.div_add_mod] at ha
    refine ⟨ha,?_⟩
    rw [a.mask _ hj,ite_eq_left hl] at ha
    obtain ⟨hs,he⟩ := a.hv.scaled_score rfl a.hi a.budget (a.inv.scores.dot j hj).1 hl
    obtain ⟨hf,hu,-⟩ := Softmax.exponent ha (a.inv.scores.words hj).2 a.hv.scale hn.2.1
      (a.hv.budget a.budget) le_rfl hs hr he (hg j hj hl) hn.2.2
    exact ⟨hf,hu.trans (by norm_num)⟩
  obtain ⟨pair,used⟩ := soft.p32 _ hk
  cases he : emulated (j/2) with
  | true =>
    obtain ⟨u,hf,hx⟩ := pair
    have h := projection hf
    rw [ite_eq_left he] at hx
    exact ⟨u,h.1,h.2.1,h.2.2,by simpa using hx⟩
  | false =>
    have hd := a.H.book.input.decode
    have setup := v.setup (Cut.checked hd) a.H.book.input a.page a.inv.lane a.hv.keys a.hv.keyCount
    have src := v.sources setup (a.inv.scores.inputs a.H) (a.B.z == 0)
    obtain ⟨u,hf,h₀,h₁⟩ := hardware_pair hd a.fixed v.path (soft_pc v a.page) src soft.register.bias hk he used
    have h := projection hf
    refine ⟨u,h.1,h.2.1,h.2.2,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one j with hz|hz
    · rw [hz]; rwa [show 2*(j/2) = j by omega] at h₀
    · rw [hz]; rwa [show 2*(j/2)+1 = j by omega] at h₁

end Track

end Lachesis.FA4.Out.Exact
