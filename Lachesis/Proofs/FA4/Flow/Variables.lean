import Proofs.FA4.Flow.Reply
import Proofs.FA4.Flow.Divide
import Proofs.FA4.Flow.KeyCount
import Proofs.Kit.Flow.Rewrite

/-!
# Variables in the loop assertions

The current and following work indices have separate names. All additions and the two divides are checked even when the following work index fails the bound. The two inner counters start at zero and the negated signed key count.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Front Lachesis.Flow

def vars (ℓ : KLaunch) (base c i j : Nat) : Nat → Nat
  | 0 => base
  | 1 => work ℓ c i
  | 2 => ℓ.grid.1
  | 3 => ofInt 32 (keyBlocks ℓ)
  | 4 => j - 1
  | 5 => ofInt 32 ((j-1 : Nat) - keyBlocks ℓ)
  | 6 => query ℓ (work ℓ c i)
  | 7 => head ℓ (work ℓ c i)
  | 8 => batch ℓ (work ℓ c i)
  | 9 => work ℓ c i / blocks ℓ
  | 11 => work ℓ c (i+1)
  | 16 => query ℓ (work ℓ c (i+1))
  | 17 => head ℓ (work ℓ c (i+1))
  | 18 => batch ℓ (work ℓ c (i+1))
  | 19 => work ℓ c (i+1) / blocks ℓ
  | _ => 0

def env (ℓ : KLaunch) (base c i j : Nat) : Valuation := valuation ℓ (vars ℓ base c i j)

def raw : Term := .var 3
def km1 : Term := .binary (.add 32) raw (.lit 4294967295)
def inc (x : Term) : Term := .binary (.add 32) x (.lit 1)
def initialRev : Term := .unary (.neg 32) raw

def keyRules (single : Bool) : Rules := [
  (countKeys (paramTerm 524288 0 4), raw),
  (.binary (.setp .lt 32 true) raw (.lit 2), .lit single.toNat),
  (.binary (.setp .lt 32 true) km1 (.lit 1), .lit single.toNat)]

def loopRules (more : Bool) : Rules := [
  (.binary (.setp .ne 32 false) (inc (.var 4)) km1, .lit more.toNat),
  (.binary (.setp .ne 32 false) (inc (.var 5)) (.lit 4294967295), .lit more.toNat)]

def nextKey (first : Bool) : Nat → Term
  | 4 => if first then .lit 0 else inc (.var 4)
  | 5 => if first then initialRev else inc (.var 5)
  | x => .var x

def divRules (o : Nat) : Rules :=
  let div := fun (f : Bool) (n : Term) (a : Nat) =>
    divide f n (paramTerm (a+4) 0 4) (paramTerm (a+8) 0 1) (paramTerm (a+8) 1 1)
  let w := Term.var (o+1)
  let q := Term.var (o+9)
  let b := Term.var (o+8)
  [(div true w 3407872,q), (div false w 3407872,q),
   (remainder w q (paramTerm 3407872 0 4), .var (o+6)),
   (div false q 3932160,b),
   (remainder q b (paramTerm 3932160 0 4), .var (o+7))]

def startRules (active : Bool) : Rules :=
  (.binary (.setp .ge 32 true) (.var 1) (paramTerm 4456448 0 4), .lit (!active).toNat) ::
  divRules 0

def stepRules (active : Bool) : Rules :=
  (.binary (.add 32) (.var 1) (.var 2), .var 11) ::
  (.binary (.setp .lt 32 true) (.var 11) (paramTerm 4456448 0 4), .lit active.toNat) ::
  divRules 10

/-- Only these variables occur in a tile header. -/
def nextTile (x : Nat) : Term :=
  if x = 1 ∨ 6 ≤ x ∧ x ≤ 9 then .var (x+10) else .var x

def rowBase : Term := .binary (.shl 32) (.var 6) (.lit 8)

def oTerms (k u : Nat) : List Term :=
  [.lit (64*u), if k = 0 then rowBase else .binary (.or 32) rowBase (.lit 128), .var 7, .var 8]

def skipRow (k j : Nat) : Term :=
  let n := Term.binary (.sub 32) (paramTerm 262144 0 4) rowBase
  let z := if k = 0 then n else .binary (.add 32) n (.lit 4294967168)
  .binary (.setp .le 32 true) z (.lit j)

def lseTerm (k j : Nat) : Term :=
  let h := Term.unary (.cvt 64 32 true) (.var 7)
  let b := Term.unary (.cvt 64 32 true) (.var 8)
  let y := Term.binary (.mulLo 64) (paramTerm 1310744 0 8) h
  let z := Term.ternary (.madLo 64) (paramTerm 1310752 0 8) b y
  let a := Term.binary (.add 64) (paramTerm 1310720 0 8) (.binary (.shl 64) z (.lit 2))
  let r := Term.binary (.or 64) (.unary (.cvt 64 32 true) rowBase) (.lit j)
  .disp (.binary (.add 64) a (.binary (.shl 64) r (.lit 2))) 64 (512 * (k : Int))

end Lachesis.FA4.Cut
