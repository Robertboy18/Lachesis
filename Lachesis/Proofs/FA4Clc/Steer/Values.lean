import Proofs.FA4Clc.Steer.Counts
import Proofs.FA4Clc.Steer.Control
import Proofs.Kit.Barriers.Dispatch.Agreement
import Proofs.Kit.Barriers.Walk.Selected

/-! # Give the invariant variables their values on a real stream -/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Flow.Barriers.Walk Front

structure Tile where
  line : Nat
  endPos : Nat
  nominal : Nat
  cap : Nat
  left : Nat
  masked : Nat
  plain : Nat

def xyz (p : Nat × Nat × Nat) : Valuation
  | 1 => p.1
  | 2 => p.2.1
  | 3 => p.2.2
  | _ => 0

def shape (ℓ : KLaunch) (j : Fin ℓ.nctas) (v : Mailbox.Stream) (t : Nat) : Tile :=
  let line := first.eval (valuation ℓ 262144 (xyz (v.tile (ℓ := ℓ) j t)))
  let ρ := valuation ℓ 262144 (fun _ => 0)
  let x := (endAt (.lit line)).eval ρ
  let n := (raw (.lit x)).eval ρ
  let cap := (limit (.lit x)).eval ρ
  let left := (AluOp.add 32).apply [n,4294967295]
  ⟨line,x,n,cap,left,(AluOp.sub 32).apply [left,cap],(AluOp.min 32 true).apply [left,cap]⟩

/-- Keep the word computations out of the arithmetic proofs. The
equation fixes every field, including all high bits, on every visit. -/
structure Work (ℓ : KLaunch) where
  home : Fin ℓ.nctas
  stream : Mailbox.Stream
  sizes : Nat → Tile
  eq : sizes = shape ℓ home stream

namespace Work

variable {ℓ : KLaunch} (w : Work ℓ) (t i : Nat)

def ofStream (j : Fin ℓ.nctas) (v : Mailbox.Stream) : Work ℓ := ⟨j,v,_,rfl⟩

def line := (w.sizes t).line
def pairIndex :=
  (column (.var 1) (.var 2) (.var 3) (.lit (w.line t))).eval
    (valuation ℓ 262144 (xyz (w.stream.tile (ℓ := ℓ) w.home t)))
def endPos := (w.sizes t).endPos
def nominal := (w.sizes t).nominal
def cap := (w.sizes t).cap
def left := (w.sizes t).left
def m := (w.sizes t).masked
def p := (w.sizes t).plain

/-- Unfold the word calculation once. -/
theorem computed :
    let σ := valuation ℓ 262144 (fun _ => 0)
    (endAt (.lit (w.line t))).eval σ = w.endPos t ∧
    (raw (.lit (w.endPos t))).eval σ = w.nominal t ∧
    (limit (.lit (w.endPos t))).eval σ = w.cap t ∧
    (AluOp.add 32).apply [w.nominal t,4294967295] = w.left t ∧
    (AluOp.sub 32).apply [w.left t,w.cap t] = w.m t ∧
    (AluOp.min 32 true).apply [w.left t,w.cap t] = w.p t := by
  simp only [line,endPos,nominal,cap,left,m,p,w.eq,shape,and_self]

theorem before : (AluOp.add 32).apply [w.nominal t,4294967295] = w.left t :=
  (w.computed t).2.2.2.1

def masks := (toInt 32 (w.m t)).toNat
def rest := (toInt 32 (w.p t)).toNat
def extra := w.masks t + w.rest t

theorem total : 1 + w.extra t = max 1 (toInt 32 (w.nominal t)).toNat ∧ 1 + w.extra t ≤ 2^24 := by
  obtain ⟨_,keys,last,hleft,early,late⟩ := w.computed t
  have h := range (valuation ℓ 262144 (fun _ => 0)) (.lit (w.endPos t))
  rw [keys] at h
  have ok := split_after_first (w.nominal t)
    ((bias (.lit (w.endPos t))).eval (valuation ℓ 262144 (fun _ => 0))) h
  unfold extra masks rest
  rw [←Nat.add_assoc,←early,←late,←hleft,←last]
  exact ⟨ok.1,ok.1.le.trans ok.2⟩

/-- i is zero on the peel, then counts the additional keys including
the one just processed. A live counter at an inner cut still lacks
the increment in the closing part of the loop body. -/
def value : Valuation := fun k =>
  if k == 4 then bits (w.stream.payload t) 0 64 else
  if k == 5 then bits (w.stream.payload t) 64 64 else
  if k == 9 then w.line (t+1) else
  if k == 10 then w.line t else
  if k == 11 then w.endPos t else
  if k == 12 then w.nominal t else
  if k == 13 then w.cap t else
  if k == 14 then w.left t else
  if k == 15 then w.m t else
  if k == 16 then w.p t else
  if k == 17 then w.pairIndex t else
  if k == 19 then w.pairIndex (t+1) else
  if k == 20 then i-1 else
  if k == 21 then i-1-w.masks t else
  if k == 22 then negWord (w.nominal t) (i-1) else
  0

def view := valuation ℓ 262144 (fun j =>
    if j < 4 then xyz (pos ℓ.grid w.home.val) j else w.value t i j)

theorem get (k : Nat) (lo : 4 ≤ k) (lt : k < 1024) : w.view t i k = w.value t i k := by
  simp [view,valuation,lt,not_lt.mpr lo]

def Agree (ρ σ : Valuation) := ∀ n j k h,
  (param n j k h).eval ρ = (param n j k h).eval σ

private theorem agree (v : Valuation) : Agree (w.view t i) (valuation ℓ 262144 v) := by
  intro n j k h
  simp only [param,view,parameter_eval]

private theorem standard_of (ρ σ : Valuation) (params : Agree ρ σ)
    (row : Nat) (endp n cap left masked plain : Nat)
    (e10 : ρ 10 = row) (e11 : ρ 11 = endp) (e12 : ρ 12 = n)
    (e13 : ρ 13 = cap) (e14 : ρ 14 = left) (e15 : ρ 15 = masked) (e16 : ρ 16 = plain)
    (c11 : (endAt (.lit row)).eval σ = endp) (c12 : (raw (.lit endp)).eval σ = n)
    (c13 : (limit (.lit endp)).eval σ = cap) (c14 : (AluOp.add 32).apply [n,4294967295] = left)
    (c15 : (AluOp.sub 32).apply [left,cap] = masked) (c16 : (AluOp.min 32 true).apply [left,cap] = plain) :
    Rules.Correct ρ common := by
  intro z inZ
  unfold Agree at params
  simp only [common,List.mem_cons,List.not_mem_nil,or_false] at inZ
  rcases inZ with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [endAt,add,sub,Term.eval,e10,e11,params] using c11
  · simpa only [raw,FA4.countKeys,adjust,minimum,diff,add,shift,Term.eval,e11,e12,params] using c12
  · simpa only [limit,bias,adjust,add,shift,Term.eval,e11,e13,params] using c13
  · simpa only [minus1,add,Term.eval,e12,e14] using c14
  · simpa only [sub,Term.eval,e14,e13,e15] using c15
  · simpa only [minimum,Term.eval,e14,e13,e16] using c16

set_option maxRecDepth 192 in
theorem standard : Rules.Correct (w.view t i) common := by
  obtain ⟨a,b,c,d,e,f⟩ := w.computed t
  exact standard_of _ _ (w.agree t i (fun _ => 0)) (w.line t) (w.endPos t) (w.nominal t)
    (w.cap t) (w.left t) (w.m t) (w.p t) rfl rfl rfl rfl rfl rfl rfl a b c d e f

theorem sameRow {ρ σ : Valuation} (params : Agree ρ σ) (x y z : Term)
    (ex : x.eval ρ = σ 1) (ey : y.eval ρ = σ 2) (ez : z.eval ρ = σ 3) :
    (row x y z).eval ρ = first.eval σ := by
  unfold Agree at params
  simp only [first,row,sectionTerms,pick,FA4.divide,FA4.remainder,lower,ite_true,Term.eval,ex,ey,ez,params]

theorem sameColumn {ρ σ : Valuation} (params : Agree ρ σ) (x y z r r' : Term)
    (ex : x.eval ρ = σ 1) (ey : y.eval ρ = σ 2) (ez : z.eval ρ = σ 3) (er : r.eval ρ = r'.eval σ) :
    (column x y z r).eval ρ = (column (.var 1) (.var 2) (.var 3) r').eval σ := by
  unfold Agree at params
  simp only [column,sectionTerms,pick,FA4.divide,FA4.remainder,lower,ite_true,Term.eval,ex,ey,ez,er,params]

theorem first_pair (i : Nat) : initialPair.eval (w.view 0 i) = w.pairIndex 0 :=
  sameColumn (w.agree 0 i (xyz (w.stream.tile (ℓ := ℓ) w.home 0))) (.var 1) (.var 2) (.var 3)
    (.var 10) (.lit (w.line 0)) rfl rfl rfl rfl

theorem first_tile (i : Nat) : first.eval (w.view 0 i) = w.line 0 := by
  unfold line
  rw [w.eq]
  exact sameRow (w.agree 0 i (xyz (w.stream.tile (ℓ := ℓ) w.home 0))) (.var 1) (.var 2) (.var 3)
    rfl rfl rfl

private theorem holdsBit (v : Nat) :
    cat 64 (bits v 64 64) (bits v 0 64) = v % 2^128 := by
  simp only [cat,bits,Nat.pow_zero,Nat.div_one,Nat.mod_mod]
  omega

theorem success_test (yes : Bool) (ok : (w.stream.payload t).testBit clcSuccess = yes) :
    success.eval (w.view t i) = yes.toNat := by
  change bits (cat 64 (bits (w.stream.payload t) 64 64) (bits (w.stream.payload t) 0 64)) 64 1 = _
  rw [holdsBit,← ok,Nat.toNat_testBit]
  simp only [bits,clcSuccess]
  omega

private theorem fields :
    later.eval (w.view t i) = w.line (t+1) ∧ nextPair.eval (w.view t i) = w.pairIndex (t+1) := by
  have xp : pack.eval (w.view t i) = w.stream.payload t % 2^128 := holdsBit _
  have x : (Term.part pack 0 32).eval (w.view t i) = bits (w.stream.payload t) 0 32 := by
    rw [Term.eval,xp]; unfold bits; omega
  have y : (Term.part pack 32 16).eval (w.view t i) = bits (w.stream.payload t) 32 16 := by
    rw [Term.eval,xp]; unfold bits; omega
  have z : (Term.part pack 48 16).eval (w.view t i) = bits (w.stream.payload t) 48 16 := by
    rw [Term.eval,xp]; unfold bits; omega
  have ha := w.agree t i (xyz (w.stream.tile (ℓ := ℓ) w.home (t+1)))
  constructor
  · unfold line
    rw [w.eq]
    exact sameRow ha (.part pack 0 32) (.part pack 32 16) (.part pack 48 16) x y z
  exact sameColumn ha (.part pack 0 32) (.part pack 32 16) (.part pack 48 16)
    (.var 9) (.lit (w.line (t+1))) x y z rfl

theorem coordinates : Rules.Correct (w.view t i) restore := by
  intro z inZ
  simp only [restore,List.mem_cons,List.not_mem_nil,or_false] at inZ
  rcases inZ with rfl|rfl|rfl|rfl
  · change (_ * _ + _) % 2^32 = (_ * _ + _) % 2^32
    rw [Nat.mul_comm]
  · have eq (a b : Nat) : (AluOp.mulHi 32 false).apply [a,b] = (AluOp.mulHi 32 false).apply [b,a] := by
      simp only [AluOp.apply,product,Bool.false_eq_true,ite_false,Nat.mul_comm]
    exact eq _ _
  · exact (w.fields t i).1
  exact (w.fields t i).2

#print axioms standard
#print axioms coordinates
end Work
end Lachesis.FA4Clc.Proof
