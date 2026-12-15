import Proofs.FA4.Flow.Advance
import Proofs.FA4.Flow.KeyRules
import Proofs.FA4.Flow.TileRules
import Proofs.FA4.Flow.Rows

/-!
# Interpreting the finite checker on a launch

The control choices are fixed by the launch except for two ballots in a correction loop. An LSE predicate is reduced using the signed test on the remaining rows. A passing predicate is enough to establish a valid address even when the row count has its sign bit set.
-/

namespace Lachesis.FA4.Cut.Slice

open Lachesis.Front Lachesis.Flow

def word (ℓ : KLaunch) (base c : Nat) (s : Slice) : Valuation :=
  Cut.env ℓ base c (s.o-1) s.j

def guardRow (ℓ : KLaunch) (base c t k : Nat) (s : Slice) : Bool :=
  (skipRow k (t%128)).eval (s.word ℓ base c) != 0

def Legal (ℓ : KLaunch) (base c t : Nat) (s : Slice) (x y : Bool) : Prop :=
  (flags (s.stage (passes ℓ c) (keys ℓ)) t = false → x = false ∧ y = false) ∧
  (s.stage (passes ℓ c) (keys ℓ) = .tail → 256 ≤ t → t < 384 →
    x = s.guardRow ℓ base c t 0 ∧ y = s.guardRow ℓ base c t 1)

variable {ℓ : KLaunch} {d : KDecoded} {base c t : Nat} {s : Slice} {w x y : Bool}

theorem Valid.sample (hs : s.Valid (passes ℓ c) (keys ℓ) t) (ht : t < 512)
    (h : s.Legal ℓ base c t x y) :
    (s.frame (passes ℓ c) (keys ℓ) t w).Valid (s.go (passes ℓ c) (keys ℓ) t) x y := by
  apply hs.frame ht <;> intro hb <;> exact Bool.eq_true_of_not_eq_false fun hf => by
    obtain ⟨rfl,rfl⟩ := h.1 hf
    contradiction

private theorem Valid.row (hc : Contract ℓ d)
    (ha : s.o ≤ passes ℓ c) (hp : 0 < s.o) {k : Nat} (hk : k < 2) :
    (skipRow k (t%128)).eval (s.word ℓ base c) = (s.guardRow ℓ base c t k).toNat := by
  have hi : s.o - 1 < passes ℓ c := by omega
  have hv := (rows hc hi hk (Nat.mod_lt t (by decide : 0 < 128)) base s.j).2.1
  change (skipRow k (t%128)).eval (s.word ℓ base c) = 0 ∨
    (skipRow k (t%128)).eval (s.word ℓ base c) = 1 at hv
  unfold guardRow
  rcases hv with hv | hv <;> rw [hv] <;> rfl

theorem Valid.rules (hs : s.Valid (passes ℓ c) (keys ℓ) t)
    (hc : Contract ℓ d) (hcta : c < ℓ.grid.1) (h : s.Legal ℓ base c t x y) :
    Rules.Correct (s.word ℓ base c)
      (Cut.rules (s.frame (passes ℓ c) (keys ℓ) t w) (s.go (passes ℓ c) (keys ℓ) t) x y) := by
  have hx : s.o-1 ≤ passes ℓ c := by have := hs.1; omega
  have ht := tile_rules hc hcta hx base s.j
  have hk := key_rules ℓ base c (s.o-1) s.j
  by_cases hend : passes ℓ c < s.o
  · have hh : s.stage (passes ℓ c) (keys ℓ) = .drain := by
      simp [stage,hend,show s.o ≠ 0 by omega]
    simp [Rules.Correct,Cut.rules,Slice.frame,hh]
  by_cases he : s.o = 0
  · have hh : s.stage (passes ℓ c) (keys ℓ) = .entry := by simp [stage,he]
    simp only [Slice.frame,go,hh,Cut.rules]
    intro z hz
    rcases List.mem_append.mp hz with h₀ | h₀
    · apply ht.1
      simpa only [he,Nat.zero_sub] using h₀
    · apply hk.1
      simp [keyRules] at h₀ ⊢
      exact .inl h₀
  have ha : s.o ≤ passes ℓ c := by omega
  have hp : 0 < s.o := by omega
  have step := ht.2 (by omega)
  rw [Nat.sub_add_cancel hp] at step
  rcases hs.current ha hp with ⟨hh,_⟩ | ⟨hh,hj,hj',_⟩ | ⟨hh,_⟩
  · simp only [Slice.frame,go,hh,Cut.rules]
    split
    · exact step
    · have heq : (!decide (1 < keys ℓ)) = decide (keys ℓ = 1) := by
        have := (keys_range ℓ).1
        by_cases hk1 : keys ℓ = 1
        · simp [hk1]
        · simp [hk1,show 1 < keys ℓ by omega]
      rw [heq]
      exact hk.1
  · simp only [Slice.frame,go,hh,Cut.rules]
    exact hk.2.1 hj hj'
  · simp only [Slice.frame,go,hh,Cut.rules]
    split
    · rename_i ht'
      obtain ⟨rfl,rfl⟩ := h.2 hh ht'.1 ht'.2
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Valid.row hc ha hp (by decide : 0 < 2)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Valid.row hc ha hp (by decide : 1 < 2)
      exact step _ hz
    · exact step

private theorem tile_env (ℓ : KLaunch) (i j c b x : Nat)
    (hx : x < 4 ∨ 6 ≤ x ∧ x ≤ 9 ∨ 1024 ≤ x) :
    (nextTile x).eval (Cut.env ℓ b c i j) = Cut.env ℓ b c (i+1) 0 x := by
  by_cases hl : 1024 ≤ x
  · have h : ¬(x = 1 ∨ 6 ≤ x ∧ x ≤ 9) := by omega
    simp [nextTile, h, Term.eval, Cut.env, valuation, not_lt_of_ge hl]
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem tail_env (ℓ : KLaunch) (i j c b x : Nat) (f : Bool)
    (hx : x < 4 ∨ 6 ≤ x ∧ x ≤ 9 ∨ 1024 ≤ x) :
    (nextKey f x).eval (Cut.env ℓ b c i j) = Cut.env ℓ b c i (j+1) x := by
  by_cases hl : 1024 ≤ x
  · have h : nextKey f x = .var x := by unfold nextKey; split <;> first | rfl | omega
    simp [h, Term.eval, Cut.env, valuation, not_lt_of_ge hl]
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allowed_static {s : Stage} {z : Nat} (hs : s ≠ .loop) (h : allowed s z) :
    z < 4 ∨ 6 ≤ z ∧ z ≤ 9 ∨ 1024 ≤ z := by
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  tauto

theorem Valid.transport (hs : s.Valid (passes ℓ c) (keys ℓ) t) (ha : s.o ≤ passes ℓ c)
    {b src : Bank} {v : State}
    (hb : Flow.Holds (s.word ℓ base c) b v)
    (hr : realizes b (s.frame (passes ℓ c) (keys ℓ) t w).shift
      (allowed ((s.next (passes ℓ c) (keys ℓ) t).stage (passes ℓ c) (keys ℓ)))
      (header src ((s.next (passes ℓ c) (keys ℓ) t).frame (passes ℓ c) (keys ℓ) t w))) :
    let q := s.next (passes ℓ c) (keys ℓ) t
    Flow.Holds (q.word ℓ base c) (bank (header src (q.frame (passes ℓ c) (keys ℓ) t w))) v := by
  dsimp only
  by_cases he : s.o = 0
  · by_cases ht : t < 480
    · apply hb.realizes _ hr
      intro z _
      simp [word,Slice.next,Slice.frame,Frame.shift,he,stage,ht,Term.eval,
        show s.j = 0 by have := hs.2.2.2; omega]
    · have h : t / 32 ≠ 14 := by omega
      apply holds_bank
      simp [header,Slice.next,Slice.frame,stage,he,ht,h,show ¬t < 416 by omega,
        show ¬t < 384 by omega, show ¬t < 256 by omega]
  have hp : 0 < s.o := by omega
  apply hb.realizes _ hr
  intro z hz
  have outer (hnext : s.next (passes ℓ c) (keys ℓ) t = ⟨s.o+1,0⟩)
      (hshift : (s.frame (passes ℓ c) (keys ℓ) t w).shift = nextTile) :
      ((s.frame (passes ℓ c) (keys ℓ) t w).shift z).eval (s.word ℓ base c) =
        (s.next (passes ℓ c) (keys ℓ) t).word ℓ base c z := by
    rw [hnext] at hz ⊢
    rw [hshift]
    have hst : (Slice.mk (s.o+1) 0).stage (passes ℓ c) (keys ℓ) ≠ .loop := by
      simp [stage]; split_ifs <;> simp
    have h := tile_env ℓ (s.o-1) s.j c base z (allowed_static hst hz)
    rw [Nat.sub_add_cancel hp] at h
    exact h
  have inner (hnext : s.next (passes ℓ c) (keys ℓ) t = ⟨s.o,s.j+1⟩)
      (hshift : (s.frame (passes ℓ c) (keys ℓ) t w).shift = nextKey (decide (s.j = 0))) :
      ((s.frame (passes ℓ c) (keys ℓ) t w).shift z).eval (s.word ℓ base c) =
        (s.next (passes ℓ c) (keys ℓ) t).word ℓ base c z := by
    rw [hnext] at hz ⊢
    rw [hshift]
    by_cases hj : s.j+1 < keys ℓ
    · exact (key_rules ℓ base c (s.o-1) s.j).2.2 hj z
    have hn := (hs.next ha).2.1
    rw [hnext] at hn
    have hst : (Slice.mk s.o (s.j+1)).stage (passes ℓ c) (keys ℓ) ≠ .loop := by
      simp only [stage]
      simp only at hn
      split_ifs <;> first | decide | omega
    exact tail_env ℓ (s.o-1) s.j c base z _ (allowed_static hst hz)
  rcases hs.current ha hp with ⟨hstage,hj⟩ | ⟨hstage,hp',hj,hrole⟩ | ⟨hstage,hj,-⟩
  · by_cases hw : t/32 = 13
    · have hr : ¬multi t := by simp [multi]; omega
      exact outer (by simp [Slice.next,he,hr]) (by simp [Frame.shift,Slice.frame,hstage,hw])
    · have hr : multi t := by have := hs.2.2.1 hp ha; simp [multi]; omega
      exact inner (by simp [Slice.next,he,hr,hj,Nat.ne_of_gt (keys_range ℓ).1])
        (by simp [Frame.shift,Slice.frame,hstage,hw,hj])
  · have hw : t/32 ≠ 13 := by simp [multi] at hrole; omega
    exact inner (by simp [Slice.next,he,hrole,hj])
      (by simp [Frame.shift,Slice.frame,hstage,hw,show s.j ≠ 0 by omega]; rfl)
  · exact outer (by simp [Slice.next,he,hj]) (by simp [Frame.shift,Slice.frame,hstage])

end Lachesis.FA4.Cut.Slice
