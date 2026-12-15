import Proofs.Kit.Barriers.Walk.Selected
import Proofs.Kit.Barriers.Program.Watch
import Proofs.Kit.Barriers.Visits.Prologue

/-!
# Checking operands once per interval

At selected instructions, require all requested expressions and a
predicate on them. A fall through an untaken guard can contribute an
equation. Each such instruction may execute at most once before the
next input. An input starts a fresh interval, with a new valuation and
a finite choice of rules. Keep a term across the cut only by proving
that its variables are stable.

These are local assertions on arbitrary walks. Neither hitting a cut
nor executing an observed instruction is required. The same assertion
applies just before the last instruction even if it never takes a step.
-/

namespace Lachesis.Flow.Barriers.Walk

structure Intervals (K : Type) where
  first : K
  split : Instr Nat → Bool
  labels : List K
  stable : Nat → Bool
  external : K → InputsAt
  sources : Instr Nat → Option (List (Src Nat))
  check : K → Nat → Instr Nat → List Term → List Term → Bool

namespace Intervals

structure Snapshot (K : Type) where
  frame : Frame
  label : K
  zeros : List Term
  used : List Nat
  deriving DecidableEq, Repr

instance {K} : Hashable (Snapshot K) := ⟨fun s => hash s.frame.pc⟩

variable {K : Type} (w : Intervals K) (p : Program) (inp : Inputs)

/-- The regular liveness proposal, with the new observation roots. -/
def watch : Watch where
  sources i := if w.split i then some [] else w.sources i
  allow _ _ _ _ := true

def slice (control : Nat → Bool) (code : List Line) (fuel : Nat) : Option Program := do
  let info ← code.mapM fun x => do
    let u ← w.watch.extra x.2
    match x.2 with
    | .clcQuery _ a .. => return { u with inputs := [a] }
    | .shfl .. => uses x.2
    | _ => return u
  let sites ← Program.backward control code.toArray info.toArray fuel
  return ⟨code.toArray,sites⟩

def ready (code : List Line) :=
  p.checked && code.zipIdx.all fun (line,pc) => (w.watch.sources line.2).isNone || p.sites[pc]?.any (·.active)

def trimmed (pc : Nat) (b : Bank) : Frame :=
  let k := Watch.next p pc
  ⟨k,retain p k b⟩

def dropOld (s : Snapshot K) : Shift :=
  ⟨w.external s.label,w.stable,.var,fun _ t => t,0⟩

def recordZero (b : Bank) (g : Guard Nat) (v : Bool) (zs : List Term) :=
  match g with
  | some (d,test) =>
    if test != v then
      match b[d]? with
      | some (some t) => if zs.contains t then zs else t :: zs
      | _ => zs
    else zs
  | none => zs

def start (h : Frame) : Snapshot K := ⟨trimmed p h.pc (bank h.kept),w.first,[],[]⟩

def options (s : Snapshot K) (g : Guard Nat) (i : Instr Nat) : List (Snapshot K) :=
  let pc := s.frame.pc
  let b := bank s.frame.kept
  let test := branch b g
  let left := if test = some true then [] else
    [⟨trimmed p (pc+1) b,s.label,recordZero b g false s.zeros,s.used⟩]
  if test = some false then left else
  let taken (z : Bank) k :=
    trimmed p (dest p.code.size pc i) (assign (w.external k) inp z pc 0 i)
  if w.split i then
    let z := bank ((w.dropOld s).move s.frame).kept
    w.labels.map (fun k => ⟨taken z k,k,[],[]⟩) ++ left
  else
    let used := if (w.sources i).isSome then pc::s.used else s.used
    ⟨taken b s.label,s.label,recordZero b g true s.zeros,used⟩ :: left

def terms (s : Snapshot K) (args : List (Src Nat)) : Option (List Term) := do
  let vs ← args.mapM (read (simplify (w.external s.label).rules) inp.window (bank s.frame.kept))
  vs.mapM id

def accepts (s : Snapshot K) (g : Guard Nat) (i : Instr Nat) : Bool :=
  branch (bank s.frame.kept) g == some false ||
  match w.sources i with
  | none => true
  | some args => !w.split i && !s.used.contains s.frame.pc &&
    (w.terms inp s args).any (w.check s.label s.frame.pc i s.zeros)

variable [DecidableEq K]

abbrev Space (K : Type) [DecidableEq K] := Std.HashSet (Snapshot K)

def discover (h : Frame) (fuel : Nat) : Except (Option (Snapshot K)) (Space K) := do
  let mut todo := [w.start p h]
  let mut seen := (∅ : Space K)
  for _ in [:fuel] do
    let s::ss := todo | return seen
    todo := ss
    if seen.contains s then continue
    seen := seen.insert s
    let some (g,i) := p.code[s.frame.pc]? | continue
    unless w.accepts inp s g i do throw (some s)
    todo := w.options p inp s g i ++ ss
  throw none

def closed (h : Frame) (S : Space K) :=
  S.contains (w.start p h) && S.toList.all fun s =>
    match p.code[s.frame.pc]? with
    | none => true
    | some (g,i) => w.accepts inp s g i && (w.options p inp s g i).all S.contains

def verified (h : Frame) (fuel : Nat) :=
  (w.discover p inp h fuel).toOption.any (w.closed p inp h)

end Intervals
end Lachesis.Flow.Barriers.Walk
