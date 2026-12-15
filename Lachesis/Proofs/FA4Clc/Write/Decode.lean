import Proofs.FA4Clc.Write.Launch

/-!
# The three exact divisions used for a causal tile

The signed width test gets one boundary case where it would pick
a different section. At that boundary both candidate widths are one.
The multipliers for the same width can still be different.
-/

namespace Lachesis.FA4Clc.Proof.Out

open Front Flow Flow.Barriers Flow.Barriers.Walk
open FA4 (arg Divider divide_index)

def vars (ℓ : KLaunch) (p : Point) (r : Nat) : Valuation
  | 1 => p.1
  | 2 => p.2.1
  | 3 => p.2.2
  | 4 => bits r 0 64
  | 5 => bits r 64 64
  | 6 => query ℓ p
  | 7 => head ℓ p
  | 8 => batch ℓ p
  | 9 => flat ℓ p / (minor ℓ * blocks ℓ)
  | 10 => flat ℓ p % (minor ℓ * blocks ℓ)
  | 11 => (strip ℓ p).1
  | 12 =>
    let size := minor ℓ * blocks ℓ
    flat ℓ p % size % width (pairs ℓ) (minor ℓ) (flat ℓ p / size)
  | 13 => (strip ℓ p).2
  | _ => 0

def env (ℓ : KLaunch) (p : Point) (r : Nat) := valuation ℓ 262144 (vars ℓ p r)

variable {d : KDecoded} {ℓ : KLaunch} {p : Point} {r : Nat}

theorem argument (i : Nat) {off j k : Nat} (lo : off < 262144) :
    (param i off j k).eval (env ℓ p r) = arg ℓ i (off+j*k) k := by
  simp [env,param,parameter_eval,arg,Nat.mul_add,Nat.add_assoc,
    Nat.mul_add_div (by decide : 0 < 262144),Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo]

private theorem nonnegative (x : Nat) (h : x < 2^31) :
    toInt 32 x = (x : Int) := by
  rw [toInt,Nat.mod_eq_of_lt (by omega : x < 2^32),ite_eq_left h]

private theorem reverse (n x : Nat) (hx : x < n) (hn : n*256 ≤ 2^31) :
    (AluOp.add 32).apply [n,(AluOp.not 32).apply [x]] = n-1-x := by
  simp only [AluOp.apply]
  omega

theorem _root_.Lachesis.FA4Clc.Contract.correct (H : Contract ℓ d) (hp : Inside ℓ.grid p) (r : Nat) :
    Rules.Correct (env ℓ p r) decoder := by
  let s := env ℓ p r
  let count := minor ℓ * blocks ℓ
  let q := flat ℓ p / count
  let rem := flat ℓ p % count
  let w := width (pairs ℓ) (minor ℓ) q
  let c := (strip ℓ p).2
  obtain ⟨limit,col⟩ := H.limit hp
  have top := H.schedule
  rw [tiles,Nat.mul_comm] at top
  have tight : flat ℓ p < 2^31 := limit.trans_le top
  have smallQ : q < 2^31 := (Nat.div_le_self _ _).trans_lt tight
  have smallR : rem < 2^31 := (Nat.mod_le _ _).trans_lt tight
  have smallC : c < 2^31 := (H.range hp).2.trans_le col
  obtain ⟨hh,_,size,_,sections⟩ := H.sections
  have idx : linear.eval s = flat ℓ p := by
    have e : (param 15).eval s = heads ℓ := (argument 15 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide))
    have f : (param 14).eval s = blocks ℓ := (argument 14 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide))
    simp only [linear,partXY,Term.eval,e,f,AluOp.apply]
    change ((heads ℓ * p.2.2 + p.2.1) % 2^32 * blocks ℓ + p.1) % 2^32 = _
    rw [← Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod]
    rw [Nat.add_comm _ p.1,Nat.mul_comm _ (blocks ℓ),Nat.add_comm _ p.2.1]
    exact Nat.mod_eq_of_lt (tight.trans (by decide))
  have step (flip : Bool) := divide_index H.dividers.2.2.1
    (ρ := s) (n := linear) (m := param 22 4) (a := param 22 8 0 1)
    (b := param 22 8 1 1) (d := param 22) (by rw [idx]; exact tight)
    (argument 22 (ℓ := ℓ) (p := p) (r := r) (off := 4) (j := 0) (k := 4) (by decide))
    (argument 22 (ℓ := ℓ) (p := p) (r := r) (off := 8) (j := 0) (k := 1) (by decide))
    (argument 22 (ℓ := ℓ) (p := p) (r := r) (off := 8) (j := 1) (k := 1) (by decide))
    (argument 22 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide)) flip
  have byCount (flip : Bool) : (divide flip 22 linear).eval s = q := by
    have e := (step flip).1
    rw [idx,size] at e
    exact e
  have hrem : (FA4.remainder linear (.var 9) (param 22)).eval s = rem := by
    have e := (step false).2 (.var 9) (by rw [idx,size]; rfl)
    rw [idx,size] at e
    exact e
  let j := if toInt 32 q < toInt 32 (pairs ℓ / minor ℓ) then 20 else 24
  have width : arg ℓ j 0 4 = w := by
    rw [show w = _ from (signed_width H.positive.1 col smallQ).symm]
    unfold j
    split <;> first | exact H.sections.2.1 | exact H.sections.2.2.2.1
  have good : Divider ℓ j := by
    unfold j
    split <;> first | exact H.dividers.2.1 | exact H.dividers.2.2.2
  have chosen (n l k : Nat) (lo : n < 262144) :
      (select n l k).eval s = arg ℓ j (n+l*k) k := by
    have eq : (param 26).eval s = pairs ℓ / minor ℓ :=
      (argument 26 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide)).trans sections
    simp only [select,lower,Term.eval,AluOp.apply,Cmp.on,Cmp.test,eq,ite_true]
    have ne : s 9 = q := rfl
    rw [ne]
    unfold j
    by_cases hq : toInt 32 q < toInt 32 (pairs ℓ / minor ℓ)
    · simpa [hq] using argument 20 (ℓ := ℓ) (p := p) (r := r) (off := n) (j := l) (k := k) lo
    simpa [hq] using argument 24 (ℓ := ℓ) (p := p) (r := r) (off := n) (j := l) (k := k) lo
  have next := divide_index good (ρ := s) (n := .var 10) (m := select 4) (a := select 8 0 1)
    (b := select 8 1 1) (d := select 0) smallR
    (chosen _ _ _ (by decide)) (chosen _ _ _ (by decide))
    (chosen _ _ _ (by decide)) (chosen _ _ _ (by decide)) true
  rw [width] at next
  have quotient : s 11 = rem / w := rfl
  have pair : (Flow.Term.ternary (.madLo 32) (.var 9) (param 17) (.var 12)).eval s = c := by
    have arg17 : (param 17).eval s = minor ℓ :=
      argument 17 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide)
    simp only [Term.eval,arg17]
    change (q*minor ℓ+rem%w)%2^32 = _
    exact Nat.mod_eq_of_lt (smallC.trans (by decide))
  have last := divide_index H.dividers.1 (ρ := s) (n := .var 13) (m := param 18 4)
    (a := param 18 8 0 1) (b := param 18 8 1 1) (d := param 18) smallC
    (argument 18 (ℓ := ℓ) (p := p) (r := r) (off := 4) (j := 0) (k := 4) (by decide))
    (argument 18 (ℓ := ℓ) (p := p) (r := r) (off := 8) (j := 0) (k := 1) (by decide))
    (argument 18 (ℓ := ℓ) (p := p) (r := r) (off := 8) (j := 1) (k := 1) (by decide))
    (argument 18 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide)) false
  rw [hh] at last
  intro z mem
  simp only [decoder,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (_ * _ + _) % 2^32 = (_ * _ + _) % 2^32
    rw [Nat.mul_comm]
  · exact byCount true
  · exact byCount false
  · exact hrem
  · exact next.1
  · exact next.2 _ quotient
  · exact pair
  · exact last.1
  · exact last.2 _ rfl
  change (AluOp.add 32).apply [(param 14).eval s,(AluOp.not 32).apply [s 11]] = query ℓ p
  rw [show (param 14).eval s = blocks ℓ from (argument 14 (ℓ := ℓ) (p := p) (r := r) (off := 0) (j := 0) (k := 4) (by decide))]
  exact reverse _ _ (H.range hp).1 H.rows

end Lachesis.FA4Clc.Proof.Out
