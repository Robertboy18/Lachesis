import Proofs.FA4.Output.Soft.Setup

/-!
# The key boundary, at a symbolic column

A mask for each 32-column group is a right shift of all ones. The first
column tests nonzero, the last uses the signed comparison with −1 and
the interior tests zero. All select the same condition on the key index.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c} {x : ThreadTape d runs t}
  {i j k n : Nat} {S : Nat → Nat}

def imm (n : Nat) : Origin := .source 0 (.imm n)
def reg (d : Nat) : Origin := .source 0 (.reg d)
def pair (a b : Origin) : Origin := .alu (.pack 32) [a,b]

def cell (j : Nat) : Origin := .tensor (17*(j/32)) (j%32)

def scorePair (k : Nat) : Origin := pair (cell (2*k)) (cell (2*k+1))

def raw (j : Nat) : Origin := .part (scorePair (j/2)) (32*(j%2)) 32

def groupMask (u : Nat) : Origin :=
  .alu (.shr 32 false) [.alu .mov [imm 0xffffffff],reg (813-2*u)]

def maskedOperand (a : Origin) (j : Nat) : Origin :=
  let selected := Origin.alu (.and 32) [a,imm (2^(j%32))]
  if j%32 = 0 then
    .alu .selp [raw j,imm 0xff800000,.alu (.setp .ne 32 false) [selected,imm 0]]
  else if j%32 = 31 then
    .alu .selp [imm 0xff800000,raw j,.alu (.setp .gt 32 true) [a,imm 0xffffffff]]
  else
    .alu .selp [imm 0xff800000,raw j,.alu (.setp .eq 32 false) [selected,imm 0]]

def operand (peel : Bool) (j : Nat) : Origin := if peel then maskedOperand (groupMask (j/32)) j else raw j

/-- A mask is needed only on the last key tile, visited first. -/
def score (ℓ : KLaunch) (peel : Bool) (S : Nat → Nat) (j : Nat) : Nat :=
  if peel ∧ arg ℓ 1 0 4 ≤ 128*(keys ℓ-1)+j then 0xff800000 else S j

/-- Tensor columns in one score load. -/
def Cells (x : ThreadTape d runs t) (i : Nat) (S : Nat → Nat) : Prop :=
  ∀ j < 128, ∀ n, Origin.Gives x i (cell j) n → n = S j ∧ n < 2^32

theorem Visit.cells (v : Visit b f x i) (h : Scores b t f S) : Cells x i S := by
  intro j hj n he
  simpa only [Nat.div_add_mod] using v.score h (j := j/32) (k := j%32) (by omega) (by omega) he

theorem Cells.pair (h : Cells x i S) (hk : k < 64)
    (he : Origin.Gives x i (scorePair k) n) :
    n = cat 32 (S (2*k+1)) (S (2*k)) ∧ S (2*k+1) < 2^32 ∧ S (2*k) < 2^32 := by
  obtain ⟨_,_,hl,hh,rfl⟩ := he.pack
  obtain ⟨rfl,hl'⟩ := h _ (by omega) _ hl
  obtain ⟨rfl,hh'⟩ := h _ (by omega) _ hh
  exact ⟨rfl,hh',hl'⟩

theorem Cells.raw (h : Cells x i S) (hj : j < 128)
    (he : Origin.Gives x i (raw j) n) : n = S j := by
  obtain ⟨_,hp,rfl⟩ := Origin.gives_part.mp he
  obtain ⟨hpair,hh,hl⟩ := h.pair (by omega) hp
  rw [hpair]
  unfold bits cat
  rcases Nat.mod_two_eq_zero_or_one j with h'|h'
  · rw [h',show 2*(j/2) = j by omega]
    rw [show 2*(j/2) = j by omega] at hl
    omega
  · rw [h',show 2*(j/2)+1 = j by omega]
    rw [show 2*(j/2)+1 = j by omega] at hh
    omega

def maskWord (d : Nat) := (AluOp.shr 32 false).apply [0xffffffff,d]

private theorem Setup.group (s : Setup x i) (hj : j < 4)
    (h : Origin.Gives x i (groupMask j) n) :
    n = maskWord (32*(j+1) - (arg ℓ 1 0 4 - 128*(keys ℓ-1))) := by
  obtain ⟨_,_,hu,hv,hg⟩ := h.binary
  obtain ⟨_,hm,ho⟩ := hu.unary
  have hu' := Origin.determined rfl ho
  rw [hm.imm] at hu'
  have hv' := Origin.gives_source.mp hv
  simp only [TState.val,Nat.add_zero,s.mask j hj,Option.some.injEq] at hv'
  rw [Origin.determined rfl hg,hu',← hv']
  rfl

private theorem bit {a : Nat} (ha : a < 2^32) (hk : k < 32) :
    (AluOp.and 32).apply [maskWord a,2^k] % 2^32 = 0 ↔ 32 ≤ a+k := by
  change (((((2^32-1) >>> Nat.min (a%2^32) 32) &&& 2^k) % 2^32) % 2^32 = 0) ↔ _
  rw [Nat.mod_eq_of_lt (show a < 2^32 by omega),show Nat.min a 32 = min a 32 by rfl,Nat.mod_mod,Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  constructor
  · intro h
    have ht := h k
    simp [hk] at ht
    omega
  · intro h u
    by_cases he : k = u
    · subst u
      simp [show 32 ≤ min a 32 + k by omega]
    · simp [he]

private theorem sign {a : Nat} (ha : a < 2^32) :
    Cmp.gt.on 32 true (maskWord a) 0xffffffff ↔ 0 < a := by
  change decide ((-1 : Int) < toInt 32 ((2^32-1) >>> Nat.min (a%2^32) 32)) = true ↔ _
  rw [decide_eq_true_eq,Nat.mod_eq_of_lt (show a < 2^32 by omega)]
  rw [show Nat.min a 32 = min a 32 by rfl]
  by_cases he : a = 0
  · subst a; decide
  have hl : (2^32-1 : Nat) >>> min a 32 < 2^31 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hp : 2 ≤ 2^(min a 32) := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 1 ≤ min a 32)
    exact lt_of_le_of_lt (Nat.div_le_div_left hp (by decide)) (by decide)
  unfold toInt
  rw [Nat.mod_eq_of_lt (lt_trans hl (by decide))]
  rw [ite_eq_left hl]
  exact ⟨fun _ => Nat.pos_of_ne_zero he,fun _ => lt_of_lt_of_le (by decide) (Int.natCast_nonneg _)⟩

variable {g : Origin} {a w : Nat}

private theorem low {c : Cmp} (ha : a < 2^32)
    (shifted : ∀ u, Origin.Gives x i g u → u = maskWord a) (hc : c = .eq ∨ c = .ne)
    (h : Origin.Gives x i (.alu (.setp c 32 false)
      [.alu (.and 32) [g,imm (2^(j%32))],imm 0]) n) :
    n = 0 ↔ if c = .ne then 32 ≤ a+j%32 else ¬32 ≤ a+j%32 := by
  obtain ⟨_,_,hx,hz,hg⟩ := h.binary
  obtain ⟨_,_,hu,hk,hb⟩ := hx.binary
  rw [Origin.determined rfl hg,hz.imm,Origin.determined rfl hb,hk.imm,shifted _ hu]
  have hl := bit (k := j%32) ha (by omega)
  change (if c.on 32 false ((AluOp.and 32).apply [maskWord a,2^(j%32)]) 0 then 1 else 0) = 0 ↔ _
  simp only [Cmp.on]
  rcases hc with rfl|rfl <;>
    simp only [Bool.false_eq_true,↓reduceIte,Cmp.test,beq_iff_eq,bne_iff_ne,Nat.zero_mod,Int.natCast_zero,
      ne_eq,Int.natCast_eq_zero,hl] <;> simp

private theorem high (ha : a < 2^32)
    (shifted : ∀ u, Origin.Gives x i g u → u = maskWord a) (hk : j%32 = 31)
    (h : Origin.Gives x i (.alu (.setp .gt 32 true) [g,imm 0xffffffff]) n) :
    n = 0 ↔ ¬32 ≤ a+j%32 := by
  obtain ⟨_,_,hu,hk',hg⟩ := h.binary
  rw [Origin.determined rfl hg,hk'.imm,shifted _ hu,AluOp.apply]
  have hs := sign ha
  have he : 0 < a ↔ 32 ≤ a+j%32 := by omega
  simp only [hs.trans he]
  simp

/-- The same three predicates occur on the peeled and middle causal
blocks. In particular the shift may be larger than a whole group. -/
theorem mask_select (ha : a < 2^32)
    (shifted : ∀ u, Origin.Gives x i g u → u = maskWord a)
    (value : ∀ u, Origin.Gives x i (raw j) u → u = w)
    (he : Origin.Gives x i (maskedOperand g j) n) :
    n = if 32 ≤ a+j%32 then 0xff800000 else w := by
  simp only [maskedOperand] at he
  split at he
  · obtain ⟨_,_,_,hu,hv,hw,hg⟩ := he.ternary
    rw [Origin.determined rfl hg,value _ hu,hv.imm,AluOp.apply]
    simp only [low ha shifted (.inr rfl) hw,↓reduceIte]
  · split at he
    · rename_i hk
      obtain ⟨_,_,_,hu,hv,hw,hg⟩ := he.ternary
      rw [Origin.determined rfl hg,value _ hv,hu.imm,AluOp.apply]
      simp only [high ha shifted hk hw,ite_not]
    · obtain ⟨_,_,_,hu,hv,hw,hg⟩ := he.ternary
      rw [Origin.determined rfl hg,value _ hv,hu.imm,AluOp.apply]
      simp only [low ha shifted (.inl rfl) hw,reduceCtorEq,↓reduceIte,ite_not]

theorem Visit.scalar (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S) (hj : j < 128)
    {peel : Bool} (he : Origin.Gives x i (operand peel j) n) :
    n = Softmax.score ℓ peel S j := by
  cases peel
  · exact (v.cells h).raw hj he
  let a := 32*(j/32+1) - (arg ℓ 1 0 4 - 128*(keys ℓ-1))
  rw [mask_select (a:=a) (j:=j) (g:=groupMask (j/32)) (by unfold a; omega)
    (fun _ => s.group (by omega)) (fun _ => (v.cells h).raw hj) he]
  simp only [Softmax.score,true_and]
  simp only [show (32 ≤ a+j%32) = (arg ℓ 1 0 4 ≤ 128*(keys ℓ-1)+j) by unfold a; apply propext; omega]

end Lachesis.FA4.Out.Softmax
