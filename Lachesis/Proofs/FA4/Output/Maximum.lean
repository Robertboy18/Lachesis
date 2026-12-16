import Proofs.FA4.Output.Soft.Center
import Proofs.FA4.Output.InputCoords
import Proofs.Kit.Value.Select

/-!
# Which score did the softmax keep?

A four-way reduction covers two adjacent columns in each group of eight.
Each active block has at least one unmasked key. A later reduction
also compares the previous maximum, possibly still minus infinity. The predicate that retains it is
shared by the rescale and the offset.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (MaxInput Maxima f32 Ex)
open Lachesis.Front (KLaunch KDecoded)

variable {p : Bool} {S : Nat → Nat} {old m scale a n : Nat}

private def leaves (p : Bool) (old : Nat) (S : Nat → Nat) (a j : Nat) : Set Nat :=
  { w | (!p && a == 0) ∧ w = old ∨ ∃ k ≤ j, w = S (8*k+2*a) ∨ w = S (8*k+2*a+1) }

private theorem arm_max (h : ∀ k < 128, MaxInput (S k)) (ho : p = false → MaxInput old)
    (a j : Nat) (ha : a < 4) (hj : j ≤ 15) :
    Maxima (leaves p old S a j) (arm AluOp.image p {old} (fun k => {S k}) a j) := by
  induction j with
  | zero =>
    rw [arm]
    have h₀ := (h (2*a) (by omega)).single
    have h₁ := (h (2*a+1) (by omega)).single
    split
    next hp =>
      rw [show leaves p old S a 0 = {old} ∪ {S (2*a)} ∪ {S (2*a+1)} by
        ext w; simp [leaves,hp]; tauto]
      exact (ho (by simp at hp; exact hp.1)).single.three h₀ h₁
    next hp =>
      rw [show leaves p old S a 0 = {S (2*a)} ∪ {S (2*a+1)} by
        ext w; simp [leaves,hp]; tauto]
      exact h₀.two h₁
  | succ j ih =>
    have hl : leaves p old S a (j+1) =
        leaves p old S a j ∪ {S (8*(j+1)+2*a)} ∪ {S (8*(j+1)+2*a+1)} := by
      ext x
      simp only [leaves,Set.mem_ofPred_eq,Set.mem_union,Set.mem_singleton_iff]
      constructor
      · rintro (h|⟨k,hk,h⟩)
        · exact .inl (.inl (.inl h))
        rcases Nat.eq_or_lt_of_le hk with rfl|hk
        · exact h.imp_left (fun ht => .inr ht)
        · exact .inl (.inl (.inr ⟨k,by omega,h⟩))
      · rintro ((h|h)|h)
        · exact h.imp_right fun ⟨k,hk,h⟩ => ⟨k,by omega,h⟩
        · exact .inr ⟨_,le_rfl,.inl h⟩
        · exact .inr ⟨_,le_rfl,.inr h⟩
    rw [arm,hl]
    exact (ih (by omega)).three (h _ (by omega)).single (h _ (by omega)).single

theorem Peak.source (hm : Peak p old S m) (h : ∀ k < 128, MaxInput (S k))
    (ho : p = false → MaxInput old) :
    ((p = false ∧ m = old) ∨ ∃ k < 128, m = S k) ∧
    (∀ k < 128, (f32.ex false (S k)).Below (f32.ex false m)) ∧
    (p = false → (f32.ex false old).Below (f32.ex false m)) := by
  have g (a) (ha : a < 4) := arm_max h ho a 15 ha le_rfl
  have red := ((g 0 (by decide)).two (g 1 (by decide))).three (g 2 (by decide)) (g 3 (by decide))
  obtain ⟨_,hin,hmax⟩ := red m hm
  have leaf (a : Nat) (ha : a < 4) (hl : m ∈ leaves p old S a 15) :
      (p = false ∧ m = old) ∨ ∃ k < 128, m = S k := by
    rcases hl with ⟨hp,rfl⟩|⟨k,hk,he|he⟩
    · exact .inl ⟨by simp at hp; exact hp.1,rfl⟩
    · exact .inr ⟨_,by omega,he⟩
    · exact .inr ⟨_,by omega,he⟩
  refine ⟨?_,?_,?_⟩
  · rcases hin with ((h|h)|h)|h <;> exact leaf _ (by decide) h
  · intro k hk
    apply hmax
    have hl : S k ∈ leaves p old S (k%8/2) 15 := by
      refine .inr ⟨k/8,by omega,?_⟩
      rcases Nat.mod_two_eq_zero_or_one k with h|h
      · exact .inl (congrArg S (by omega))
      · exact .inr (congrArg S (by omega))
    have ha : k%8/2 = 0 ∨ k%8/2 = 1 ∨ k%8/2 = 2 ∨ k%8/2 = 3 := by omega
    rcases ha with h|h|h|h <;> rw [h] at hl
    · exact .inl (.inl (.inl hl))
    · exact .inl (.inl (.inr hl))
    · exact .inl (.inr hl)
    · exact .inr hl
  · intro hp
    apply hmax
    exact .inl (.inl (.inl (.inl ⟨by simp [hp],rfl⟩)))


variable {ℓ : KLaunch} {d : KDecoded} {c k : Nat} {b : Matrix.Block ℓ c}

theorem count (hv : TileShape ℓ d) :
    128*(keys ℓ-1) < seqK ℓ ∧ seqK ℓ ≤ 128*keys ℓ := by
  have h := hv.keyCount
  have hk := hv.keys
  unfold seqK at hk ⊢
  unfold keyBlocks toInt at h
  split at h <;> omega

theorem masked_score (hv : TileShape ℓ d) (b : Matrix.Block ℓ c) (S : Nat → Nat) (hk : k < 128) :
    score ℓ (b.z == 0) S k =
      if 128*(keys ℓ-1-b.z)+k < seqK ℓ then S k else 0xff800000 := by
  have ht := count hv
  have hz := b.hz
  simp only [score,beq_iff_eq,← show seqK ℓ = arg ℓ 1 0 4 from rfl]
  split_ifs <;> first | rfl | omega

/-- The numerical argument consumes this equality at every column.
The decoded score-producing program supplies it for its own mask. -/
def Mask (n start : Nat) (S X : Nat → Nat) : Prop :=
  ∀ k < 128, X k = if start+k < n then S k else 0xff800000

theorem TileMask (hv : TileShape ℓ d) (b : Matrix.Block ℓ c) (S : Nat → Nat) :
    Mask (seqK ℓ) (128*(keys ℓ-1-b.z)) S (score ℓ (b.z == 0) S) :=
  fun _ hk => masked_score hv b S hk

theorem active (hv : TileShape ℓ d) (b : Matrix.Block ℓ c) :
    128*(keys ℓ-1-b.z) < seqK ℓ := by have := (count hv).1; omega

variable {z start len : Nat} {X : Nat → Nat}

theorem sanitize_eq (h : (f32.ex false m).fin = true) :
    sanitize AluOp.apply id m = m := by
  generalize he : f32.ex false m = e at h
  unfold sanitize nonempty
  simp only [AluOp.apply,id,he,show f32.ex false 0xff800000 = .inf true from rfl]
  cases e <;> first | rfl | contradiction

/-- The block peak is the maximum of all active scores and, after
the first iteration, the saved word. There is always an active key,
so sanitizing the peak is the identity. -/
theorem Peak.maximum {peak : Nat} (hp : Peak (z == 0) old X peak)
    (mask : Mask len start S X) (act : start < len)
    (h : ∀ k < 128, S k < 2^32 ∧ (f32.ex false (S k)).fin = true)
    (ho : z ≠ 0 → MaxInput old) :
    ((z ≠ 0 ∧ peak = old) ∨ ∃ k < 128, start+k < len ∧ peak = S k) ∧
    (∀ k < 128, start+k < len → val f32 (S k) ≤ val f32 peak) ∧
    (z ≠ 0 → (f32.ex false old).fin = true → val f32 old ≤ val f32 peak) ∧ sanitize AluOp.apply id peak = peak := by
  have hi (k) (hk : k < 128) : MaxInput (X k) := by
    rw [mask _ hk]
    split
    · exact ⟨(h k hk).1,.inl (h k hk).2⟩
    · exact ⟨by decide,.inr rfl⟩
  obtain ⟨hin,hmax,hprev⟩ := hp.source hi (fun hf => ho (by simpa using hf))
  have hb (k) (hk : k < 128) (hv' : start+k < len) :
      (f32.ex false peak).fin = true ∧ val f32 (S k) ≤ val f32 peak := by
    specialize hmax k hk
    rw [mask _ hk,ite_eq_left hv'] at hmax
    exact hmax (h k hk).2
  have hf := (hb 0 (by decide) (by omega)).1
  have hs : (z ≠ 0 ∧ peak = old) ∨ ∃ k < 128, start+k < len ∧ peak = S k := by
    rcases hin with ⟨h₁,h₂⟩|⟨k,hk,he⟩
    · exact .inl ⟨by simpa using h₁,h₂⟩
    rw [mask _ hk] at he
    split at he
    · exact .inr ⟨k,hk,by assumption,he⟩
    · rw [he] at hf
      contradiction
  exact ⟨hs,fun k hk hj => (hb k hk hj).2,fun hz hf => (hprev (by simpa using hz) hf).2,
    sanitize_eq hf⟩

/-- The saved word is either the previous one or an active score. It
bounds this block unless the threshold kept the old word with factor one.
The bias uses the same word in either case. -/
theorem Center.saved (hm : Center (z == 0) scale X old m a n)
    (mask : Mask len start S X) (act : start < len)
    (h : ∀ k < 128, S k < 2^32 ∧ (f32.ex false (S k)).fin = true)
    (ho : z ≠ 0 → old < 2^32 ∧ (f32.ex false old).fin = true) :
    (z ≠ 0 → val f32 old ≤ val f32 m) ∧
    ((z ≠ 0 ∧ m = old) ∨ ∃ k < 128, start+k < len ∧ m = S k) ∧
    ((z ≠ 0 ∧ m = old ∧ a = 0x3f800000) ∨
      ∀ k < 128, start+k < len → val f32 (S k) ≤ val f32 m) ∧
    ∃ scaled, (single .mul).gives [scale,m] scaled ∧ (single .sub).gives [0,scaled] n := by
  obtain ⟨peak,ref,scaled,hp,hsel,hmul,hoff⟩ := hm
  obtain ⟨hs,hb,hprev,hsan⟩ := hp.maximum mask act h (fun hz => ⟨(ho hz).1,.inl (ho hz).2⟩)
  have eq : ref = m ∧ ((z ≠ 0 ∧ m = old ∧ a = 0x3f800000) ∨ m = peak) := by
    rw [hsan] at hsel
    split at hsel
    · obtain ⟨_,rfl,_,rfl⟩ := hsel
      exact ⟨rfl,.inr rfl⟩
    next hn =>
      obtain ⟨_,delta,e,-,-,-,rfl,rfl,rfl⟩ := hsel
      refine ⟨rfl,?_⟩
      let test := threshold.apply [delta,0xc1000000]
      change (z ≠ 0 ∧ (if test = 0 then peak else old) = old ∧
        (if test = 0 then e else 0x3f800000) = 0x3f800000) ∨ (if test = 0 then peak else old) = peak
      split
      · exact .inr rfl
      · exact .inl ⟨by simpa using hn,rfl,rfl⟩
  rw [eq.1] at hmul
  refine ⟨?_,?_,?_,scaled,hmul,hoff⟩
  · intro hz
    rcases eq.2 with ⟨_,rfl,_⟩|rfl
    · exact le_rfl
    · exact hprev hz (ho hz).2
  · rcases eq.2 with h|rfl
    · exact .inl ⟨h.1,h.2.1⟩
    exact hs
  · rcases eq.2 with keep|rfl
    · exact .inl keep
    exact .inr hb

#print axioms Peak.source
#print axioms Peak.maximum
#print axioms Center.saved

end Lachesis.FA4.Out.Softmax
