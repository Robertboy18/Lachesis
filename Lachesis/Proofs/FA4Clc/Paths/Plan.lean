import Proofs.FA4Clc.Routing.Commands
import Proofs.FA4Clc.Steer.Control
import Proofs.FA4.Matrix.Operands
import Proofs.FA4.Stats.Inspect
import Proofs.Kit.Barriers.Walk.Record

/-!
# Observations along the causal path

A row consists of synchronization sites, data sites and branch targets.
The targets make it possible to place even a partial run. Between records
the PC increases and no jump can cross another record. The optional
correction and zero-fill arms need no choice in this list.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Flow Flow.Barriers Flow.Barriers.Walk
open FA4.Matrix (qk pv qBase kvBase)

inductive Row
  | initial | peel | more (masked transition : Bool) | tail (transition : Bool) | drain
  deriving DecidableEq, Repr

def row (a b : Part) : Row :=
  match b with
  | .peel => .peel
  | .masked => .more true false
  | .plain => .more false (a != .plain)
  | .answer _ => .tail (a != .plain)
  | _ => .drain

def Row.sync (t : Nat) (won : Bool) : Row → List Nat
  | .initial => Routing.prologue (t/32)
  | .peel => Routing.peel (t/32) won
  | .more m _ => Routing.repeatKey (t/32) won m
  | .tail _ => Routing.tail (t/32) won (t%32 == 0)
  | .drain => Routing.draining (t/32) won

def mulPC (o edge : Bool) (g j : Nat) :=
  if o then (if edge then 1232+42*g else 987+112*g) + 3*j + (if j < 6 then 0 else 2)
  else (if edge then 874+61*g else 1073+99*g) + j

def multiplies (o edge : Bool) : List Nat :=
  [0,1].flatMap fun g => (List.range 8).map fun j => mulPC o edge g j

def soft (score pack : Nat) : List Nat :=
  [score-1,score+52,pack+19,pack+20,pack+32,pack+33,pack+34] ++
  (List.range 4).flatMap fun j => [score+17*j,pack+9*j+(if j = 3 then 4 else 0)]

def Row.extra (a : Nat) : Row → List Nat
  | .initial => 0 ::
    if a < 8 then [1357] else if a < 12 then [1357,5258]
    else if a = 12 then [726,730,731] else if a = 13 then [191]
    else if a = 14 then [335] else [318]
  | .peel =>
    if a < 8 then [1415,2691] ++ soft 1451 2647
    else if a < 12 then [5376]
    else if a = 12 then [801,873,934,947,951] ++ multiplies false true
    else if a = 14 then [392,421,435,445,453,463,473,486,497,507,518,531,541]
    else []
  | .more m transition =>
    if a < 8 then
      if m then [2841,3468,4105] ++ soft 2859 4061
      else (if transition then [4251] else []) ++ [4256,4485,5058] ++ soft 4273 5014
    else if a < 12 then [5401,5631]
    else if a = 12 then [962,986,1006,1072,1098,1118,1127,1184,1188] ++
      multiplies true false ++ multiplies false false
    else if a = 14 then [550,560,575,585,600,613,623]
    else []
  | .tail transition =>
    if a < 8 then (if transition then [4251] else []) ++ [5203,5209,5210]
    else if a < 12 then [5863,5865,5866,6212,6214,6218,6219,6566,6568]
    else if a = 12 then [1199,1203,1207,1231,1251,1273,1293,1302,1306] ++ multiplies true true
    else if a = 13 then [238,249,252,253,257,259,260,261,262,265,266]
    else if a = 14 then [631,639,643]
    else []
  | .drain => 6656 ::
    if a < 8 then [5251,5258] else if a < 12 then []
    else [1357,5258] ++ if a = 12 then [1352,1355,1356]
      else if a = 13 then [317] else if a = 14 then [694] else [334]

def Row.pcs (t : Nat) (won : Bool) (r : Row) : List Nat :=
  (r.sync t won ++ r.extra (t/32)).mergeSort

def rows : List Row :=
  [.initial,.peel,.more true false,.more false true,.more false false,.tail true,.tail false,.drain]

def sites : Std.HashSet Nat :=
  Std.HashSet.ofList ([0,8,12,13,14,15].flatMap fun a =>
    rows.flatMap fun r => r.pcs (32*a) true)

def args : Instr Nat → List (Src Nat)
  | .ld .weak (.sp .shared) 4 [_] a | .st .weak (.sp .shared) 4 a [_] => [a]
  | .mma _ d _ a _ b desc _ _ acc => [d,a,b,desc,acc]
  | .cpBulk (.sp .shared) _ dst .. => [dst]
  | _ => []

open Term in
def queryTerm := add (param 14) (unary (.not 32) (.var 10))

def batchTerm := FA4.divide false (.var 17) (param 18 4) (param 18 8 0 1) (param 18 8 1 1)
def headTerm := FA4.remainder (.var 17) batchTerm (param 18)

/-- In a repeated iteration the live counter still lacks the increment
at the back edge. On the first repetition its initializer is zero. -/
def keyTerm (first : Bool) := sub minus2 (if first then .lit 0 else inc (.var 20))

open Term in
def rowTerm (t : Nat) :=
  binary (.or 32) (.lit t) (binary (.shl 32) queryTerm (.lit 8))

abbrev Observation := Nat × (Nat → Bool → Term)

def fixed (n : Nat) (x : Term) : Observation := (n,fun _ _ => x)

def inputRegs (src row map piece : Nat) (idx : Bool → Term) : List Observation :=
  [fixed src (.lit (Front.paramGeneric+262144*(map+1))),fixed (src+2) (.lit (64*piece)),
   (row,fun _ f => idx f), fixed 298 headTerm, fixed 296 batchTerm]

def inputKey (f : Bool) := Term.binary (.shl 32) (keyTerm f) (.lit 7)
def firstKey := Term.binary (.shl 32) (.var 14) (.lit 7)
def firstQuery := Term.binary (.shl 32) queryTerm (.lit 8)

/-- Extra register observations at a data site. Each expression uses
the variables of the incoming control cut. -/
def observe (pc : Nat) : List Observation :=
  if (400 ≤ pc && pc < 700) || 1400 ≤ pc then
    match pc with
    | 434 => inputRegs 356 348 6 0 (fun _ => firstKey)
    | 444 => inputRegs 365 348 6 1 (fun _ => firstKey)
    | 462 => inputRegs 382 319 5 0 (fun _ => firstQuery)
    | 472 => inputRegs 391 319 5 1 (fun _ => firstQuery)
    | 496 => inputRegs 414 407 5 0 (fun _ => add firstQuery (.lit 128))
    | 506 => inputRegs 423 407 5 1 (fun _ => add firstQuery (.lit 128))
    | 530 => inputRegs 445 348 7 0 (fun _ => firstKey)
    | 540 => inputRegs 454 348 7 1 (fun _ => firstKey)
    | 574 => inputRegs 484 476 6 0 inputKey
    | 584 => inputRegs 493 476 6 1 inputKey
    | 612 => inputRegs 520 476 7 0 inputKey
    | 622 => inputRegs 529 476 7 1 inputKey
    | 1451 => [fixed 1043 (param 9),fixed 1044 (Term.binary (.pack 32) (param 9) (param 9)),
        fixed 4 (param 0),fixed 5 (param 1),fixed 1078 (.var 14),fixed 1057 queryTerm,
        (1046,fun t _ => .lit (128*(t/128))), (1047,fun t _ => .lit t)]
    | 2859 => [fixed 2759 (param 9),fixed 4 (param 0),(2770,fun _ f => keyTerm f),
        (2755,fun t _ => add (param 1) (rowTerm t))]
    | 4273 => [fixed 4454 (param 9)]
    | 5863 => [fixed 5840 (param 9),fixed 4 (param 0),fixed 5 (param 1),
        fixed 5732 (param 14),fixed 5842 (Term.unary (.not 32) (.var 10)),
        fixed 5777 headTerm,fixed 5775 batchTerm,fixed 6 (param 4 32 0 8),
        fixed 7 (param 4 24 0 8),fixed 8 (param 4 0 0 8),
        (5822,fun t _ => .lit (t%128))]
    | _ => []
  else []

def registers (pc : Nat) := (observe pc).map fun r => Src.reg r.1

def terms (t : Nat) (first : Bool) (pc : Nat) :=
  (observe pc).map fun r => r.2 t first

def recorder : Recorder := ⟨sites.contains,fun pc i => registers pc ++ args i⟩

/-- Descriptors at a given position in the three-slot K/V ring. -/
def product (o first : Bool) (g slot j : Nat) : Mma :=
  let x := if o then pv g slot j (!first || j != 0) else qk g slot j (j != 0)
  { x with atype := 1, btype := 1 }

def operands (o first : Bool) (g slot j : Nat) : List Nat :=
  let x := product o first g slot j
  if o then [x.d,64+128*g,x.b,0x8210490,x.accumulate.toNat]
  else [x.d,x.a,x.b,0x8200490,x.accumulate.toNat]

def source (r pc : Nat) : Option Nat :=
  let piece (base i : Nat) := some (1024+base+16384*i)
  match pc with
  | 434 | 574 => piece (kvBase ((2*r)%3)) 0
  | 444 | 584 => piece (kvBase ((2*r)%3)) 1
  | 530 | 612 => piece (kvBase ((2*r+1)%3)) 0
  | 540 | 622 => piece (kvBase ((2*r+1)%3)) 1
  | 462 => piece (qBase 0) 0
  | 472 => piece (qBase 0) 1
  | 496 => piece (qBase 1) 0
  | 506 => piece (qBase 1) 1
  | _ => none

def products : List (Nat × FA4.Matrix.Part) :=
  [false,true].flatMap fun o => [false,true].flatMap fun edge =>
    [0,1].flatMap fun g => (List.range 8).map fun j => (mulPC o edge g j,⟨o,g,j⟩)

def scalar (t pc : Nat) : Option FA4.Stats.Request :=
  match pc with
  | 3468 | 4485 | 5209 | 5210 => some ⟨true,t,pc == 5210⟩
  | 5401 | 5865 | 5866 => some ⟨false,t%128,pc == 5866⟩
  | 5631 | 6218 | 6219 => some ⟨false,128+t%128,pc == 6219⟩
  | _ => none

def data (t : Nat) (won first : Bool) (r pc : Nat) : Option (List Nat) :=
  if 874 ≤ pc && pc ≤ 1297 then
    match products.lookup pc with
    | some a =>
      let o := a.isPV
      if won then some (operands o first a.half ((2*r+2*o.toNat)%3) a.j) else none
    | none => some []
  else if pc ∈ [249,252,257,259] && !won then none
  else if 3400 ≤ pc then some ((scalar t pc).map fun q => 1024+q.addr).toList
  else some (source r pc).toList

def operandsAt (t : Nat) (won first : Bool) (k pc : Nat) :=
  (data t won first k pc).map fun ns => terms t first pc ++ ns.map Term.lit

def entries (t : Nat) (won : Bool) (r : Row) (first : Bool) (k : Nat) : List (Record Term) :=
  (r.pcs t won).map fun pc => ⟨pc,operandsAt t won first k pc⟩

def need (t : Nat) (won : Bool) (a b : Node) : List (Record Term) :=
  (if a.1 = .entry then entries t won .initial false 0 else []) ++
  entries t won (row a.1 b.1) (a.1 == .peel) a.2.2

def travel (p : Program) (t : Nat) (won : Bool) :=
  recorder.edge refinement (lane won t routes) (need t won) p

def validate (p : Program) (t : Nat) (won : Bool) :=
  refinement.check (travel p t won) 1024 root (entry t)

end Lachesis.FA4Clc.Proof.Paths
