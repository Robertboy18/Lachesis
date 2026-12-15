import Proofs.Kit.Sym

/-!
# Kernel proofs: proposing a symbolic annotation

Untrusted: what this module proposes, `Sym.check` decides, and only the check is proved (`Sym.check_sound`).

**Cuts** are the lines a branch reaches, so a path between cuts is straight-line code, and the check explores each cut
once, its forks ending at cuts: linear in the code, never a path enumeration. A kernel may add lines (its accesses, so
`cut_holds` names their addresses' terms).

**Banks** are found by iteration: a cut's bank starts as the first bank a path brings, and a path bringing a bank that
does not fit it generalizes the cut by anti-unification (`lgg`: the terms' common shape, a fresh variable where they
differ, both total, as `fits` requires of a variable's terms) and drops a register it leaves unknown or whose terms
differ where one is not total (a load's element, say); the cut is then explored again, until every arrival fits or the
rounds run out. A cut's facts are its facts anti-unified with the arrival's, and the arrival's facts naming a
register's new variable (so a cut downstream of a loop head learns its counter's guard).
-/

namespace Lachesis.Sym

variable {R : Type} [DecidableEq R] [Repr R]

/-- The lines a branch reaches. -/
def branchTargets (code : List (Guard R × Instr R)) : List Nat :=
  (code.filterMap fun gi => match gi.2 with | .bra t => some t | _ => none).dedup

/-- The lines whose instruction is `ld`, `ld.global.nc` or `st`, for a kernel naming those accesses' addresses at cuts;
other accesses (atomics, reductions, copies, mbarrier operations) get no cut of their own. -/
def accessLines (code : List (Guard R × Instr R)) : List Nat :=
  (code.zipIdx.filter fun (gi, _) => match gi.2 with | .ld .. | .ldNc .. | .st .. => true | _ => false).map (·.2)

/-- The cuts a path from line `pc` with bank `B` and facts `Φ` reaches, with the banks and facts it brings; an error at a
line the check does not read. -/
def arrivals (code : List (Guard R × Instr R)) (regs : List R) (cuts : List Nat) : Nat → Nat → Bank R →
    List (Fact R) → Except String (List (Succ R))
  | 0, pc, _, _ => .error s!"fuel at line {pc}"
  | f + 1, pc, B, Φ => match next code regs pc B Φ with
    | none => .error s!"line {pc}: not read: {((code[pc]?).map fun gi => (reprStr gi.2).take 60).getD ""}"
    | some ns => ns.foldlM (init := []) fun acc p =>
      if p.1 ∈ cuts then pure (acc ++ [p]) else (acc ++ ·) <$> arrivals code regs cuts f p.1 p.2.1 p.2.2

/-- The registers a code writes. -/
def codeWrites (code : List (Guard R × Instr R)) : List R :=
  (code.flatMap fun gi => (writes gi.2).getD []).dedup

/-- A bank and facts as a cut's, on registers `regs`; a written register's launch value (none: only special registers
have one) dropped. -/
def toCut (regs ws : List R) (B : Bank R) (Φ : List (Fact R)) : Cut R :=
  ⟨regs.filterMap fun r => (B r).bind fun t => if t = .init r ∧ r ∈ ws then none else some (r, t), Φ.dedup⟩

/-- The largest variable a term names (0 where none). -/
def Term.maxVar : Term R → Nat
  | .var x => x
  | .ld _ _ _ a | .op _ a => a.maxVar
  | .cons a b => max a.maxVar b.maxVar
  | _ => 0

def Fact.maxVar : Fact R → Nat
  | .sign t _ => t.maxVar

/-- The variables a term names. -/
def Term.vars : Term R → List Nat
  | .var x => [x]
  | .ld _ _ _ a | .op _ a => a.vars
  | .cons a b => a.vars ++ b.vars
  | _ => []

def Fact.vars : Fact R → List Nat
  | .sign t _ => t.vars

/-- Anti-unification's table: each pair of differing subterms with its variable, and the next variable. -/
abbrev Tbl (R : Type) := List ((Term R × Term R) × Nat) × Nat

/-- The variable standing for the pair of differing subterms `p`, `t`, both total: the table's, or the next number. -/
def freshFor (ini : R → Bool) (p t : Term R) : StateT (Tbl R) Option (Term R) := do
  guard (p.total ini && t.total ini)
  let (tb, n) ← get
  match tb.lookup (p, t) with
  | some x => pure (.var x)
  | none => set (((p, t), n) :: tb, n + 1); pure (.var n)

/-- A term with each subterm the table pairs as an arrival's replaced by its variable. -/
def Term.abstract (tb : List ((Term R × Term R) × Nat)) (t : Term R) : Term R :=
  match tb.find? (·.1.2 == t), t with
  | some (_, x), _ => .var x
  | none, .ld w k i a => .ld w k i (a.abstract tb)
  | none, .op o a => .op o (a.abstract tb)
  | none, .cons a b => .cons (a.abstract tb) (b.abstract tb)
  | none, t => t

def Fact.abstract (tb : List ((Term R × Term R) × Nat)) : Fact R → Fact R
  | .sign t pos => .sign (t.abstract tb) pos

/-- A term's arguments. -/
def Term.args : Term R → List (Term R)
  | .cons a as => a :: as.args
  | _ => []

/-- A term with its computations on literals folded, as `mkOp` folds them. -/
def Term.fold : Term R → Term R
  | .op o as => mkOp o as.fold.args
  | .ld w k i a => .ld w k i a.fold
  | .cons a as => .cons a.fold as.fold
  | t => t

/-- **Anti-unification**: the most specific term of which `p` and `t` are both instances, a variable where they differ,
one per pair of differing subterms (so every register of a cut shares them), the cut's own variable `p` kept while it
stands for one subterm; with `fold`, `t` with the table's pairs abstracted where that folds back to `p`, or `p` where
it folds to `t` (a literal the check's `mkOp` folded, as a counter's start); none where such a pair is not total. -/
def lgg (ini : R → Bool) (fold : Bool) : Term R → Term R → StateT (Tbl R) Option (Term R)
  | .ld w k i a, .ld w' k' i' b =>
    if w = w' ∧ k = k' ∧ i = i' then (Term.ld w k i ·) <$> lgg ini fold a b else freshFor ini (.ld w k i a) (.ld w' k' i' b)
  | .op o a, .op o' b => if o = o' then (Term.op o ·) <$> lgg ini fold a b else freshFor ini (.op o a) (.op o' b)
  | .cons a as, .cons b bs => do return .cons (← lgg ini fold a b) (← lgg ini fold as bs)
  | p, t => if p = t then pure p else do
    let (tb, n) ← get
    match p with
    | .var x => if tb.any (·.2 == x) then freshFor ini p t else do
        guard (t.total ini); set (((p, t), x) :: tb, n); pure p
    | _ =>
      let q := t.abstract tb
      if fold ∧ q ≠ t ∧ (q.subst (tb.map fun ((a, _), x) => (x, a))).fold = p then pure q
      else if fold ∧ (p.subst (tb.map fun ((_, b), x) => (x, b))).fold = t then pure p
      else freshFor ini p t

/-- Two facts of one sign anti-unified. -/
def factLgg (ini : R → Bool) (fold : Bool) : Fact R → Fact R → StateT (Tbl R) Option (Fact R)
  | .sign p b, .sign t b' => if b = b' then (Fact.sign · b) <$> lgg ini fold p t else failure

/-- A cut `C` at line `c` generalized to fit `B` and `Φ`: each register's term anti-unified with `B`'s, one table for
all, fresh variables numbered past every variable either names; a register `B` leaves unknown, or `lgg` fails on,
dropped; the cut's facts kept, and anti-unified with `Φ`'s of their sign, and `Φ`'s naming a register's new variable,
kept where they name only the registers' variables (others would multiply each round), a bare variable's sign
dropped. -/
def generalize (ini : R → Bool) (fold : Bool) (c : Nat) (C : Cut R) (B : Bank R) (Φ : List (Fact R)) : Cut R :=
  let ps : List (R × Term R × Term R) := C.regs.filterMap fun x => (B x.1).map fun t => (x.1, x.2, t)
  let n := max (c * 100000) (max (ps.foldl (fun m x => max m (max x.2.1.maxVar x.2.2.maxVar)) 0)
    ((C.facts ++ Φ).foldl (fun m f => max m f.maxVar) 0) + 1)
  let reg := fun ((acc, st) : List (R × Term R) × Tbl R) ((r, p, t) : R × Term R × Term R) =>
    match (lgg ini fold p t).run st with
    | some (q, st') => (acc ++ [(r, q)], st')
    | none => (acc, st)
  let (rs, st) := ps.foldl reg ([], ([], n))
  let rv := rs.flatMap (·.2.vars)
  let ok := fun (q : Fact R) => q.vars.all (· ∈ rv) && !(match q with | .sign (.var _) _ => true | _ => false)
  let keep := fun (fs : List (Fact R)) (q : Fact R) => if q ∈ fs then fs else fs ++ [q]
  let fs := C.facts.foldl (fun fs q => if ok q then keep fs q else fs) []
  let (fs, st) := C.facts.foldl (fun (fs, st) p => Φ.foldl (fun (fs, st) t => match (factLgg ini fold p t).run st with
    | some (q, st') => if ok q then (keep fs q, st') else (fs, st)
    | none => (fs, st)) (fs, st)) (fs, st)
  let fs := Φ.foldl (fun fs t => let q := t.abstract st.1; if q ≠ t ∧ ok q then keep fs q else fs) fs
  ⟨rs, fs⟩

/-- Whether a term names no cut variable. -/
def Term.closed : Term R → Bool
  | .var _ => false
  | .ld _ _ _ a | .op _ a => a.closed
  | .cons a as => a.closed && as.closed
  | _ => true

/-- A cut `C` at line `c` made to fit `B` and `Φ` outright, where `generalize` leaves it unchanged (a variable an earlier
register's match bound is met again): a closed term `B` repeats kept, every other made the register's variable where
both terms are total, else dropped; the facts `Φ` has kept. -/
def flatten (ini : R → Bool) (regs : List R) (c : Nat) (C : Cut R) (B : Bank R) (Φ : List (Fact R)) : Cut R :=
  ⟨C.regs.filterMap fun (r, p) => (B r).bind fun t => if t = p ∧ p.closed then some (r, p)
    else if t.total ini && p.total ini then some (r, .var (c * 100000 + regs.idxOf r)) else none,
   C.facts.filter (· ∈ Φ)⟩

/-- A cut `C` whose registers `B` fits, with only the facts `Φ` gives (so facts only shrink where registers fit). -/
def weaken (ini : R → Bool) (C : Cut R) (B : Bank R) (Φ : List (Fact R)) : Option (Cut R) := do
  let θ ← matchBank C.regs B
  guard (θ.all (·.2.total ini) && C.regs.all fun (r, p) => B r == some (p.subst θ))
  pure ⟨C.regs, C.facts.filter fun f => Φ.contains (f.subst θ)⟩

/-- One round: each pending arrival, with the line it left, fits its cut, or starts, weakens or generalizes it (modulo
folding first, plainly where that changes nothing), whose paths are then explored, its arrivals still pending dropped. -/
def inferStep (code : List (Guard R × Instr R)) (ini : R → Bool) (cr : List Nat × List R × List R) :
    List (Nat × Cut R) × List (Nat × Succ R) → Except String (List (Nat × Cut R) × List (Nat × Succ R))
  | (banks, []) => pure (banks, [])
  | (banks, (_, c, B, Φ) :: rest) =>
    let upd := match banks.lookup c with
      | none => some (toCut cr.2.1 cr.2.2 B Φ)
      | some C => if fits ini C B Φ then none else (weaken ini C B Φ).orElse fun _ =>
        let C' := generalize ini true c C B Φ
        let C' := if C' = C then generalize ini false c C B Φ else C'
        some (if C' = C then flatten ini cr.2.1 c C B Φ else C')
    match upd with
    | none => pure (banks, rest)
    | some C' => do
      let ar ← arrivals code cr.2.1 cr.1 (code.length + 1) c (bankOf C'.regs) C'.facts
      pure ((c, C') :: banks.filter (·.1 != c), rest.filter (·.1 != c) ++ ar.map (c, ·))

/-- **The proposed annotation** for a code entered at line `e`, launched with the registers `ini` given values, cuts at
its branch targets and the `extra` lines. Where no arrival is pending, every path is explored again and an arrival a
cut no longer fits (its facts grew since) is pending again; none left, the annotation is proposed. -/
def infer (code : List (Guard R × Instr R)) (ini : R → Bool) (e : Nat := 0) (extra : List Nat := [])
    (rounds : Nat := 10000) :
    Except String (Ann R) := do
  let cuts := (branchTargets code ++ extra).dedup
  let regs := Lachesis.codeRegs code
  let ws := codeWrites code
  let start := fun (_ : Unit) => (List.map (code.length + 1, ·)) <$>
    if e ∈ cuts then pure [(e, entryBank, [])] else arrivals code regs cuts (code.length + 1) e entryBank []
  let rec go : Nat → List (Nat × Cut R) × List (Nat × Succ R) → Except String (Ann R)
    | 0, _ => .error "rounds"
    | k + 1, (banks, []) => do
      let ar ← banks.foldlM (init := ← start ()) fun acc (c, C) =>
        (acc ++ ·.map (c, ·)) <$> arrivals code regs cuts (code.length + 1) c (bankOf C.regs) C.facts
      match ar.filter fun (_, c, B, Φ) => !((banks.lookup c).map fun C => fits ini C B Φ).getD false with
      | [] => pure ⟨banks, regs⟩
      | bad => go k (banks, bad)
    | k + 1, st => do go k (← inferStep code ini (cuts, regs, ws) st)
  go rounds ([], ← start ())

/-- The proposal and the check's verdict, for a report: the cuts proposed, or where the proposal stopped. -/
def verdict (code : List (Guard R × Instr R)) (ini : R → Bool) (extra : List Nat := []) : String :=
  match infer code ini 0 extra with
  | .error e => s!"refused: {e}"
  | .ok A => if check code 0 ini A (code.length + 1) then s!"accepted ({A.cuts.length} cuts, {code.length} lines)"
    else s!"proposal rejected ({A.cuts.length} cuts)"

end Lachesis.Sym
