import Proofs.FA4.Flow.KeyCount
import Proofs.FA4.Flow.Divide
import Proofs.Kit.Barriers.Walk.Interpreter

/-!
# Causal steering expressions

Use the word returned by the divider as is. Only equality between
roles, the range of the rounded count and the signed split are needed
for their control. Identifying the strip as an address is a later proof.
-/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers.Walk Term

def param (i : Nat) (off := 0) (j := 0) (k := 4) :=
  parameter (262144*(i+1) + off) j k

def add := binary (.add 32)
def inc (t : Term) := add t (.lit 1)
def sub := binary (.sub 32)
def lower := binary (.setp .lt 32 true)
def diff := binary (.setp .ne 32 false)
def shift := binary (.shr 32 false)
def hi := binary (.mulHi 32 false)
def cv := unary (.cvt 32 16 false)
def minimum := binary (.min 32 true)
def pack := binary (.pack 64) (.var 4) (.var 5)
def success := Term.part pack 64 1

def sectionTerms (x y z : Term) : Term × Term × Term :=
  let flat := ternary (.madLo 32) (ternary (.madLo 32) (param 15) z y) (param 14) x
  let q := FA4.divide true flat (param 22 4) (param 22 8 0 1) (param 22 8 1 1)
  let rem := FA4.remainder flat q (param 22)
  (q,rem,lower q (param 26))

def pick (p : Term) (off := 0) (j := 0) (k := 4) :=
  ternary .selp (param 20 off j k) (param 24 off j k) p

def row (x y z : Term) : Term :=
  let (_,rem,p) := sectionTerms x y z
  FA4.divide true rem (pick p 4) (pick p 8 0 1) (pick p 8 1 1)

/-- The same section quotient and remainder identify the head/batch pair.
The row has already been reduced to a variable at this point. -/
def column (x y z line : Term) : Term :=
  let (q,rem,p) := sectionTerms x y z
  ternary (.madLo 32) q (param 17) (FA4.remainder rem line (pick p))

def first := row (.var 1) (.var 2) (.var 3)
def later := row (.part pack 0 32) (.part pack 32 16) (.part pack 48 16)
def initialPair := column (.var 1) (.var 2) (.var 3) (.var 10)
def nextPair := column (.part pack 0 32) (.part pack 32 16) (.part pack 48 16) (.var 9)

def endAt (r : Term) :=
  add (sub (param 1) (param 0)) (binary (.shl 32) (sub (param 14) r) (.lit 8))

def adjust (x : Term) := add x (shift (binary (.shr 32 true) x (.lit 31)) (.lit 25))
def raw (z : Term) := minimum (FA4.countKeys (param 1)) (FA4.countKeys z)
def bias (z : Term) := adjust (add z (.lit 4294967040))
def limit (z : Term) := binary (.max 32 true) (binary (.shr 32 true) (bias z) (.lit 7)) (.lit 0)

def minus1 := add (.var 12) (.lit 4294967295)
def minus2 := add (.var 12) (.lit 4294967294)
def neg := unary (.neg 32) (.var 12)

def common : Rules :=
  [(endAt (.var 10),.var 11),(raw (.var 11),.var 12),(limit (.var 11),.var 13),
   (minus1,.var 14),(sub (.var 14) (.var 13),.var 15),(minimum (.var 14) (.var 13),.var 16)]

def restore : Rules :=
  let z := Term.part pack 48 16
  let y := Term.part pack 32 16
  let a := ternary (.madLo 32) (param 15) z y
  let f := ternary (.madLo 32) a (param 14) (.part pack 0 32)
  [(ternary (.madLo 32) z (param 15) y,a),
   (hi f (param 22 4),hi (param 22 4) f),
   (later,.var 9),(nextPair,.var 19)]

def entry (t : Nat) : Frame :=
  ⟨0,[(0,some (.lit t)),(1,some (.var 1)),(2,some (.var 2)),(3,some (.var 3))]⟩

end Lachesis.FA4Clc.Proof
