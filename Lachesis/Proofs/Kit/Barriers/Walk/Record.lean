import Proofs.Kit.Barriers.Walk.Selected

/-!
# Extra observations on a control path

Keep the PC of each requested instruction, including a disabled one.
An enabled instruction also records selected scalar arguments. The
requests affect the live registers of the checker, never the program.
-/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol

structure Record (α : Type) where
  pc : Nat
  values : Option (List α) := some []
  deriving DecidableEq, Repr

/-- Instantiate a symbolic observation in the valuation at the cut. -/
def Record.eval (ρ : Valuation) (r : Record Term) : Record Nat :=
  ⟨r.pc,r.values.map (List.map fun x => x.eval ρ)⟩

structure Recorder where
  keep : Nat → Bool
  inputs : Nat → Instr Nat → List (Src Nat)

namespace Recorder

variable (w : Recorder)

/-- Request a site even if none of its results are live. -/
def compile (code : List Line) (fuel : Nat) : Option Program := do
  let info ← code.zipIdx.mapM fun ((_,i),pc) => do
    let u ← uses i
    let u := match i with
      | .clcQuery _ a .. => { u with inputs := [a] }
      | _ => u
    if w.keep pc then
      return { u with inputs := w.inputs pc i ++ u.inputs, report := some fun _ _ => some [] }
    return u
  let sites ← Program.backward (fun _ => false) code.toArray info.toArray fuel
  return ⟨code.toArray,sites⟩

def ready (p : Program) :=
  p.checked && (List.range p.sites.size).all fun pc =>
    !w.keep pc || p.sites[pc]?.any (·.active)

/-- At each selected site consume one entry of the requested list. -/
def record (p : Program) (inp : Inputs) (b : Bank) (pc : Nat) (xs : List (Record Term)) :
    Except Failure (List (Record Term)) :=
  if w.keep pc then
    match p.code[pc]? with
    | none => .error (.missing pc)
    | some (g,i) =>
      match branch b g with
      | none => .error (.guard pc (g.bind fun z => b[z.1]?))
      | some take =>
        match (if take then ((w.inputs pc i).mapM (read id inp.window b)).bind (List.mapM id) else some []),xs with
        | some ns,y::ys =>
          if y = ⟨pc, if take then some ns else none⟩ then .ok ys else .error (.operand pc i)
        | _,_ => .error (.operand pc i)
  else .ok xs

/-- One finite transition. The last one continues all the way to exit.
Every intermediate one ends at the last requested record. -/
def scan (p : Program) (a : InputsAt) (inp : Inputs) (word : LocalWord) (last : Bool) :
    Nat → Nat → Bank → Nat → List (Record Term) → Except Failure (Frame × Nat)
  | 0,pc,_,_,_ => .error (.timeout pc)
  | fuel+1,pc,b,n,xs =>
    if xs.isEmpty && !last then .ok (⟨pc,retain p pc b⟩,n) else
    match p.sites[pc]? with
    | none => .error (.missing pc)
    | some z =>
      let v := if z.active then b else bank (retain p z.next b)
      match w.record p inp v z.next xs with
      | .error e => .error e
      | .ok ys =>
        match select p a inp v z.next n with
        | .error e => .error e
        | .ok tick =>
          let k := n + count word tick.got
          if tick.exits then
            if last && ys.isEmpty then .ok (⟨p.code.size,[]⟩,k)
            else .error (.closed pc)
          else scan p a inp word last fuel tick.next tick.bank k ys

variable {Q K : Type} (r : Refinement Q K) (l : Lane Q) (need : K → K → List (Record Term))

def edge (p : Program) (a : K) (h : Frame) (b : K) : Except Failure Frame :=
  let s := r.change a b
  match w.scan p s.inputs l.inp r.word (l.last (r.label b)) (p.code.size+1)
      h.pc (bank h.kept) 0 (need a b) with
  | .error e => .error e
  | .ok (u,n) => if n = s.delta then .ok (s.move u) else .error (.closed u.pc)

def script : Point K → List (Point K) → List (Record Nat)
  | _,[] => []
  | a,b::bs => (need a.key b.key).map (Record.eval a.valuation) ++ script b bs

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}

/-- Read the observations directly from the states of an actual run. -/
def sample (e : Env Nat L) (s : State) : Option (Record Nat) :=
  if w.keep s.pc then
    some ⟨s.pc,e.code[s.pc]?.bind fun (g,i) =>
      if g.eval e s = some true then (w.inputs s.pc i).mapM (s.val e) else none⟩
  else none

def log (x : Tape e rs) : Nat → List (Record Nat)
  | 0 => []
  | i+1 => log x i ++ (w.sample e (x.st i)).toList

variable {w} {p : Program} {z : Site} {pc : Nat} {code : List Line} {fuel : Nat}

theorem code_eq (ok : w.compile code fuel = some p) : p.code = code.toArray := by
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  rfl

theorem silent (ok : w.ready p) (atPc : p.sites[pc]? = some z) (off : z.active = false) :
    w.keep pc = false := by
  have lt := (Array.getElem?_eq_some_iff.mp atPc).1
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 pc (List.mem_range.mpr lt)
  simpa [atPc,off] using test

end Recorder
end Lachesis.Flow.Barriers.Walk
