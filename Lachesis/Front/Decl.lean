import Front.Kit

/-!
# Reading declarations, bodies and modules

The readers beside the statement reader (`Kit.lean`): a declaration (S:2808–3321, S:4113–4298), a body's items
(S:26260–26470), a module's top level (S:47892–48750) and an entry's directives (S:49037–49349, S:49952–50070), each
read straight from tokens. As with an instruction (`done`), a word no reader takes fails the item (`headDecl`), so a
qualifier is never dropped. Names stay names here. Binding them is the environment's (block scoping, S:26277–26280),
as `Names.name` resolves a register for the statement reader.
-/

namespace Lachesis.Front

/-! ## Declarations -/

/-- One declared name: a register range `%r<N>` (S:4283–4298), or a name with its array extents (`[]` unsized,
S:4113–4132) and initializer. -/
structure Item where
  name : String
  range : Option Nat := none
  dims : List (Option Nat) := []
  init : PTX.VarInit := .none
  deriving DecidableEq, Repr

/-- A declaration: `.reg` or a state space, its linkage, alignment, vector and type, and its names. -/
structure Decl where
  linkage : Option String := none
  space : String
  align : Option Nat := none
  vec : Nat := 1
  ty : String
  items : List Item
  deriving DecidableEq, Repr

/-- The words of a declaration's head, up to its first name, each without its dot. A token of several dotted words
gives each word, and `.align N` is one word `align N`. PTX lets the spaces between `.ptr`, its space and `.align` be
eliminated (S:3184, S:3197–3200) and says nothing of the other head words. Read liberally, any head words may be
joined so: ptxas accepts `.reg.b64`, as in Transformer Engine's inline assembly. -/
def headOf : List Tok → List String × List Tok
  | .word w :: ts => if w.startsWith "." then
      let ws := (w.drop 1).toString.splitOn "."
      match ws.getLast?, ts with
      | some "align", .word n :: ts => let (h, r) := headOf ts; (ws.dropLast ++ s!"align {n}" :: h, r)
      | _, ts => let (h, r) := headOf ts; (ws ++ h, r)
    else ([], .word w :: ts)
  | ts => ([], ts)

/-- A nonempty list separated by commas: what `p` reads, then more after each `,`, and the tokens that remain. -/
def commas {α : Type} (p : List Tok → Except String (α × List Tok)) (ts : List Tok) :
    Except String (List α × List Tok) :=
  go ts.length ts
where
  go (n : Nat) (ts : List Tok) : Except String (List α × List Tok) := do
    let (x, ts) ← p ts
    match n, ts with
    | n + 1, .punct ',' :: ts => do let (xs, r) ← go n ts; pure (x :: xs, r)
    | _, ts => pure ([x], ts)

/-- A declaration's head, read by membership as an opcode's qualifiers are: linkage, space, alignment, vector and type.
A `.ptr` hint's own space and alignment, the words after `.ptr`, are read and dropped, since no rule reads them
(S:3157–3184; `SURFACE.md`, Hints). A word left over fails the declaration, and `.const` as the hint's space is
refused. A `.const` variable is read as a declaration, which `decodeKernelText` lays out nowhere. -/
def headDecl (h : List String) : Except String (List Item → Decl) := do
  let (own, ptrWords) := match h.span (· != "ptr") with | (a, _ :: b) => (a, some b) | (a, []) => (a, none)
  let take (ws : List String) (xs : List String) : Option String × List String :=
    match ws.find? xs.contains with | some x => (some x, ws.erase x) | none => (none, ws)
  let alignOf (ws : List String) : Except String (Option Nat × List String) :=
    match ws.find? (·.startsWith "align ") with
    | some a => do pure (some (← natOf (a.drop 6).toString), ws.erase a)
    | none => pure (none, ws)
  if (ptrWords.getD []).any (· == "const") then throw "refused: a .ptr .const hint (S:3157–3184), a pointer into .const, which no window holds"
  let (lk, ws) := take own ["visible", "extern", "weak"]
  let (sp, ws) := take ws ["reg", "const", "global", "shared", "local", "param"]
  let (al, ws) ← alignOf ws
  let (v, ws) := take ws ["v2", "v4"]
  let (ty, ws) := take ws (PTX.declTypes.map (·.1))
  if let some pw := ptrWords then
    let (_, pw) := take pw ["global", "shared", "local"]
    let (_, pw) ← alignOf pw
    if !pw.isEmpty then throw s!"not read: .{pw.head!} in .ptr"
  if !ws.isEmpty then throw s!"not read: .{ws.head!}"
  let some sp := sp | throw "a declaration without a state space"
  let some ty := ty | throw "a declaration without a type"
  pure fun items => { linkage := lk, space := sp, align := al, vec := if v == some "v4" then 4 else if v == some "v2" then 2 else 1, ty, items }

/-- An array's extents. -/
def dimsOf : List Tok → Except String (List (Option Nat) × List Tok)
  | .punct '[' :: .punct ']' :: ts => do let (ds, r) ← dimsOf ts; pure (none :: ds, r)
  | .punct '[' :: .word d :: .punct ']' :: ts => do let (ds, r) ← dimsOf ts; pure (some (← natOf d) :: ds, r)
  | ts => pure ([], ts)

/-- An integer literal, an initializer's value or element. -/
def litOf : List Tok → Except String (Int × List Tok)
  | .word v :: ts => do pure (← intOf v, ts)
  | _ => throw "an integer initializer expected"

/-- One name with its range, extents and initializer. -/
def itemOf (reg : Bool) : List Tok → Except String (Item × List Tok)
  | .word nm :: .punct '<' :: .word k :: .punct '>' :: ts =>
    if !reg then throw s!"{nm}<{k}>: a range of variables"
    -- ptxas reads `%r10` as `%r` and 10 even where `%r1<3>` is in scope (Tests/FrontProbes `digitRange`)
    else if nm.back.isDigit then throw s!"not covered: {nm}<{k}>, a register range whose prefix ends in a digit"
    else do pure ({ name := nm, range := some (← natOf k) }, ts)
  | .word nm :: ts => do
    -- ptxas reads a name's trailing numeral as a 32-bit number: `%r05` and `%r4294967301` are `%r5`, a variable's name
    -- too where a register range has its prefix (Tests/FrontProbes `padded`, `wideSuffix`, `paddedVar`)
    let n := (nm.toList.reverse.takeWhile Char.isDigit).reverse
    if n.length > 1 && n.head? == some '0' || 2 ^ 32 ≤ (String.ofList n).toNat?.getD 0 then
      throw s!"not covered: {nm}, a name whose numeral ptxas may read as another spelling's"
    let (dims, ts) ← dimsOf ts
    match ts with
    | .punct '=' :: .punct '{' :: ts => do
      let (vs, ts) ← match ts with | .word _ :: _ => commas litOf ts | ts => pure ([], ts)
      let .punct '}' :: ts := ts | throw s!"{nm}: an unclosed initializer"
      pure ({ name := nm, dims, init := .array vs }, ts)
    | .punct '=' :: ts@(.word _ :: _) => do
      let (x, ts) ← litOf ts
      pure ({ name := nm, dims, init := .scalar x }, ts)
    | ts => pure ({ name := nm, dims }, ts)
  | _ => throw "a declared name expected"

/-- A declaration and the tokens after its names: all its names (`many`, for a statement) or one (for a parameter).
Declaring a register, variable or parameter with the name of a special register the front end reads is refused by
name (`launchedNames`, `varying`). The front end reads that name as the special register (`srcS`, `mov`), whereas
ptxas reads a register so named as the special register until it is written, and a variable so named as the variable
(`cuobjdump -sass`; Tests/FrontProbes `clockBefore`, `litOwn`). A function's, entry's or label's name is not checked:
ptxas rejects each such text. -/
def Decl.of (many : Bool) (ts : List Tok) : Except String (Decl × List Tok) := do
  let (h, ts) := headOf ts
  let mk ← headDecl h
  let reg := h.contains "reg"
  let (is, ts) ← if many then commas (itemOf reg) ts else do let (i, r) ← itemOf reg ts; pure ([i], r)
  if let some i := is.find? fun i => launchedNames.contains i.name || (varying.lookup i.name).isSome then
    throw s!"refused: {i.name} declared, a special register's name (S:2314-2393)"
  pure (mk is, ts)

/-- A declaration statement (`Decl.of`, its names separated by commas) through its `;`; in a body, a function-scoped
`.param` declares a call's argument (`Bind.arg`, S:3083–3088). -/
def declStmt (ts : List Tok) : Except String (Decl × List Tok) := do
  let (dc, ts) ← Decl.of true ts
  let .punct ';' :: ts := ts | throw "a declaration ends with ;"
  pure (dc, ts)

/-! ## Bodies -/

/-- A body's item (S:26260–26470): a block's braces, a declaration, a label (with its `.branchtargets` list,
S:48777–48784), an instruction statement. -/
inductive BItem
  | open | close | decl (d : Decl) | label (l : String) | targets (l : String) (ls : List String) | stmt (s : Stmt)
  deriving Repr

/-- The tokens of an instruction statement through its `;`, braces a vector opens included. -/
def stmtToks (d : Nat) : List Tok → Option (List Tok × List Tok)
  | t :: ts =>
    if t == .punct ';' && d == 0 then some ([t], ts) else do
      let d' := if t == .punct '{' || t == .punct '[' then d + 1 else if t == .punct '}' || t == .punct ']' then d - 1 else d
      let (s, r) ← stmtToks d' ts
      pure (t :: s, r)
  | [] => none

/-- A `.branchtargets` list: words separated by commas, through the `;`; a range of labels (`L<2>`, S:48786) refused by
name. -/
def namesOf (ts : List Tok) : Except String (List String × List Tok) := do
  let (ws, ts) ← commas (fun
    | .word _ :: .punct '<' :: _ => throw "refused: .branchtargets range shorthand (S:48786)"
    | .word w :: ts => pure (w, ts)
    | _ => throw "a list of names expected") ts
  let .punct ';' :: ts := ts | throw "a list of names expected"
  pure (ws, ts)

/-- The spelling of a DWARF label (S:2299–2304). A section reference has a leading dot (S:49511, S:49523). -/
private def dwarfName (w : String) : Bool :=
  match w.toList with
  | [] => false
  | c :: cs => (c.isAlpha || !cs.isEmpty && "_$%".contains c) &&
    cs.all (fun c => c.isAlphanum || "_$".contains c)

/-- DWARF data directives and their operand widths (S:49466–49474). -/
private def dwarfWidths : List (String × Nat) :=
  [(".b8", 8), (".b16", 16), (".b32", 32), (".b64", 64)]

/-- The name of a DWARF section, `.debug_` then a label's spelling (S:49463; the sections S:49506, S:49519 and S:49523
name): ptxas 13.3 rejects another dotted word as a reference (`.b32 .target`). -/
private def dwarfSectionName (w : String) : Bool :=
  (w.dropPrefix? ".debug_").any (dwarfName ·.toString)

/-- `.section` lines (S:49465–49484): labels, integer lists at the directive's width, or a label expression on
`.b32` or `.b64`. The lexer leaves a minus inside a word, so split it here for signed literals and label differences.
The assembler supplies relocation validity, including the same-section premise for a label difference (S:49481–49484). -/
private def dwarfLines (ts : List Tok) : Bool :=
  let ts := ts.flatMap fun
    | .word w => ((w.splitOn "-").map (fun s => if s.isEmpty then [] else [.word s])).intersperse [.punct '-'] |>.flatten
    | t => [t]
  go (ts.length + 1) none ts
where
  literal (w : String) : Option Int :=
    if w.toList.head?.any Char.isDigit then parseIntLit? w else none
  integer (width : Nat) (ts : List Tok) : Option (List Tok) := do
    let (neg, ts) := match ts with | .punct '-' :: rest => (true, rest) | _ => (false, ts)
    let .word w :: rest := ts | none
    let v ← literal w
    let v := if neg then -v else v
    let bound : Int := 2 ^ width
    if -(bound / 2) ≤ v && v < bound then some rest else none
  expression (width : Nat) : List Tok → Option (List Tok)
    | .word w :: ts => do
      if !(dwarfName w || dwarfSectionName w) then none
      else match ts with
        | .punct '+' :: ts => integer width ts
        | .punct '-' :: .word other :: ts =>
          if dwarfName w && dwarfName other then some ts else none
        | _ => some ts
    | _ => none
  go : Nat → Option Nat → List Tok → Bool
    | _, _, [] => true
    | n + 1, some width, .punct ',' :: ts => (integer width ts).any (go n (some width))
    | n + 1, _, .word w :: .word ":" :: ts => dwarfName w && go n none ts
    | n + 1, _, .word w :: ts =>
      if w.endsWith ":" then dwarfName (w.dropEnd 1).toString && go n none ts else
      match dwarfWidths.lookup w with
      | none => false
      | some width =>
        match integer width ts with
        | some ts => go n (some width) ts
        | none => width ≥ 32 && (expression width ts).any (go n none)
    | _, _, _ => false

/-- A field of `.file` or `.loc`, a non-negative integer: a file's index, timestamp and size, unsigned (S:49544,
S:49551–49557), and a location's file index, line and column (S:49591–49592). -/
private def debugNumber : Tok → Bool
  | .word w => (parseIntLit? w).any (0 ≤ ·)
  | _ => false

/-- `.loc` syntax (S:49591–49592). The source location names no instruction operand (S:49596–49597). -/
private def debugLoc (ts : List Tok) : Option (List Tok) :=
  let inl : List Tok → Option (List Tok) := fun
    | .punct ',' :: .word "inlined_at" :: a :: b :: c :: r => if [a, b, c].all debugNumber then some r else none
    | _ => none
  match ts with
  | .word ".loc" :: a :: b :: c :: ts => if ![a, b, c].all debugNumber then none else match ts with
    | .punct ',' :: .word "function_name" :: .word _ :: .punct '+' :: k :: r => if debugNumber k then inl r else none
    | .punct ',' :: .word "function_name" :: .word _ :: r => inl r
    | _ => some ts
  | _ => none

/-- Module-scope debugging directives (S:49396): `.section` (S:49463), `.file` (S:49544, S:49559) and `.loc`. -/
def debugDir : List Tok → Option (List Tok)
  | .word ".section" :: .word name :: .punct '{' :: ts =>
    let (ls, r) := ts.span (· != .punct '}')
    if dwarfSectionName name && dwarfLines ls then r.tail? else none
  | .word ".file" :: n :: .str _ :: .punct ',' :: t :: .punct ',' :: s :: ts =>
    if [n, t, s].all debugNumber then some ts else none
  | .word ".file" :: n :: .str _ :: ts => if debugNumber n then some ts else none
  | ts => debugLoc ts

/-- A body's items up to the `}` that closes it (at depth 0), and the tokens after that `}`. A `.pragma` and a `.loc`
(`debugLoc`, S:49596–49597) are consumed and dropped. The fuel, `ts.length + 1`, never runs out, since every step
consumes at least one token: `a body too long` here and `a module too long` in `topsOf` never fire. -/
def bodyOf (ts : List Tok) : Except String (List BItem × List Tok) := go (ts.length + 1) 0 ts
where
  go : Nat → Nat → List Tok → Except String (List BItem × List Tok)
  | 0, _, _ => throw "a body too long"
  | _ + 1, _, [] => throw "a body without its closing }"
  | n + 1, d, .word ".pragma" :: .str _ :: .punct ';' :: ts => go n d ts
  | n + 1, d, ts => do
    if let some ts := debugLoc ts then return ← go n d ts
    let (it, d', ts) ← match ts with
      | .punct '{' :: ts => pure (BItem.open, d + 1, ts)
      | .punct '}' :: ts => if d == 0 then return ([], ts) else pure (.close, d - 1, ts)
      | .word w :: ts =>
        if w.endsWith ":" && !w.endsWith "::" then
          let l := (w.dropEnd 1).toString
          match ts with
          | .word ".branchtargets" :: ts => do let (ls, ts) ← namesOf ts; pure (.targets l ls, d, ts)
          | ts => pure (.label l, d, ts)
        else if w == ".calltargets" || w == ".callprototype" then
          throw s!"refused: {w} (S:48830-48885)"
        else if w.startsWith "." then do
          let (dc, ts) ← declStmt (.word w :: ts)
          pure (.decl dc, d, ts)
        else stmt (.word w :: ts) d
      | ts => stmt ts d
    let (is, r) ← go n d' ts
    pure (it :: is, r)
  stmt (ts : List Tok) (d : Nat) : Except String (BItem × Nat × List Tok) := do
    let some (s, ts) := stmtToks 0 ts | throw "a statement without its ;"
    let some st := Stmt.of s | throw s!"not a statement"
    pure (.stmt st, d, ts)

/-! ## Modules -/

/-- An entry directive, with its syntax's arity (S:49002, S:49035–49038, S:49077–49079, S:49119,
S:49977–49979, S:50017, S:50050). -/
def dirOf (d : String) (xs : List Nat) : Except String PTX.EntryDir :=
  let bad := s!"wrong arity for {d}"
  let extent : Except String (Nat × Nat × Nat) := match xs with
    | [x] => .ok (x, 1, 1)
    | [x, y] => .ok (x, y, 1)
    | [x, y, z] => .ok (x, y, z)
    | _ => .error bad
  let scalar : Except String Nat := match xs with
    | [x] => .ok x
    | _ => .error bad
  match d with
  | ".maxntid" => .maxntid <$> extent
  | ".reqntid" => .reqntid <$> extent
  | ".reqnctapercluster" => .reqnctapercluster <$> extent
  | ".explicitcluster" => if xs.isEmpty then .ok .explicitcluster else .error bad
  | ".maxclusterrank" => .maxclusterrank <$> scalar
  | ".minnctapersm" => .minnctapersm <$> scalar
  | ".maxnreg" => .maxnreg <$> scalar
  | _ => .error s!"unknown directive {d}"

/-- Numbers separated by commas, or none where the next word is not one. -/
def natsOf : List Tok → Except String (List Nat × List Tok)
  | ts@(.word w :: _) => if (parseIntLit? w).isSome then
      commas (fun | .word w :: ts => do pure (← natOf w, ts) | _ => throw "a number expected") ts
    else pure ([], ts)
  | ts => pure ([], ts)

/-- An entry's directives (`dirOf`), up to the first word not beginning with `.`. -/
def dirsOf (ts : List Tok) : Except String (List PTX.EntryDir × List Tok) := go ts.length ts
where
  go : Nat → List Tok → Except String (List PTX.EntryDir × List Tok)
    | n + 1, .word w :: ts =>
      if w.startsWith "." then do
        let (xs, ts) ← natsOf ts
        let d ← dirOf w xs
        let (ds, r) ← go n ts
        pure (d :: ds, r)
      else pure ([], .word w :: ts)
    | _, ts => pure ([], ts)

/-- An entry's parameters, `(p, …)`, after the `(`. -/
def paramsOf (ts : List Tok) : Except String (List Decl × List Tok) := do
  let (ps, ts) ← commas (Decl.of false) ts
  let .punct ')' :: ts := ts | throw "a parameter list ends with )"
  pure (ps, ts)

/-- Refused by name: a target whose meaning the front end does not read, named by a module's `.target` or a litmus
file's `arch`. The refused targets are sm_75 and below (`compute_xx` being a synonym, S:48297), and `map_f64_to_f32`,
which runs `.f64` instructions as `.f32` (S:48289–48293). At sm_75 and below, every lane of an `ldmatrix` must hold a
valid address (S:34919–34921); below sm_70, the memory model does not apply (S:6799–6800); and at sm_6x and below, a
`barrier` without `.aligned` is the aligned form (S:26761–26767), and `bar.warp.sync`, `shfl.sync` and `vote.sync` must
be executed in convergence (S:26867, S:17355, S:28423). -/
def checkTarget (w spelling : String) : Except String Unit := do
  if w == "map_f64_to_f32" ||
      ((w.dropPrefix? "sm_" <|> w.dropPrefix? "compute_").bind (·.toString.toNat?)).any (· ≤ 75) then
    throw s!"refused: {spelling} (sm_75 and below: every ldmatrix lane needs a valid address, S:34919-34921, below sm_70 the memory model does not apply, S:6799-6800, at sm_6x barrier is aligned, S:26761-26767; map_f64_to_f32: .f64 as .f32, S:48289-48293)"

/-- A `.target`'s list of targets (S:47958), each checked by `checkTarget` and dropped, and the tokens after it. The
module reader likewise drops `.version`. PTX requires each form read to be available in the declared version and
target, for example `.v8` at PTX 8.8 and sm_100 (S:17988, S:18025) and `fma.f32.{f16,bf16}` at PTX 8.6 and sm_100
(S:14916, S:14922); the front end does not check this. -/
def targetsOf (ts : List Tok) : Except String (List Tok) := do
  let (ws, ts) ← commas (fun | .word w :: ts => pure (w, ts) | _ => throw "a target expected") ts
  for w in ws do checkTarget w s!".target {w}"
  pure ts

/-- A module's top-level item, after its `.version` and `.target` (`targetsOf`; S:47892–48750): its address size
(`.address_size`, which `decodeKernelText` requires to be 64), a declaration, or an `.entry` with its parameters,
directives and body. A `.pragma` and an entry's linkage are consumed and dropped. -/
inductive Top
  | addressSize (n : Nat) | decl (d : Decl)
  | entry (name : String) (ps : List Decl) (dirs : List PTX.EntryDir) (body : List BItem)
  deriving Repr

/-- Reads an `.extern .func` prototype from the token after `.func` (S:48558), and gives the tokens after it. A CUDA
runtime function's prototype (`runtime`, D-RT) has its return and parameter lists read and dropped. Refused by name:
any other function. -/
def runtimeProto (ts : List Tok) : Except String (List Tok) := do
  let params : List Tok → Except String (List Tok) := fun
    | .punct '(' :: .punct ')' :: ts => pure ts
    | .punct '(' :: ts => do pure (← paramsOf ts).2
    | ts => pure ts
  let .word nm :: ts ← params ts | throw "a function name expected"
  if (runtime.lookup nm).isNone then throw s!"refused: .func {nm}, not a CUDA runtime function (S:48558; D-RT)"
  let .punct ';' :: ts ← params ts | throw s!".extern .func {nm}: a prototype ends with ;"
  pure ts

/-- A module's items after its header (`targetsOf`). A `.pragma` and a debugging directive (`debugDir`) are dropped.
A later `.version` is not read, PTX allowing none (S:47932–47933). Not covered: a later `.target`, which PTX allows to
change the features parsing accepts (S:48023–48026) and ptxas 13.3 rejects after `.address_size` ("Parsing error near
'.target'"). An `.extern .func` prototype of a CUDA runtime function (`runtime`, D-RT) is read and dropped. Refused by
name: any other `.func` (S:48558). An `.entry`'s linkage, `.visible` or `.weak`, decides only which module's definition
a link of several takes, a weak one "only chosen after globally visible symbols" (S:49866–49868, S:49894–49899); the
front end decodes one module, whose entry either names. -/
def topsOf (ts : List Tok) : Except String (List Top) := go (ts.length + 1) ts
where
  go : Nat → List Tok → Except String (List Top)
  | 0, _ => throw "a module too long"
  | _, [] => pure []
  | n + 1, ts => match ts with
    | .word ".pragma" :: .str _ :: .punct ';' :: ts => go n ts
    | ts => do
    if let some ts := debugDir ts then return ← go n ts
    if let .word ".extern" :: .word ".func" :: ts := ts then return ← go n (← runtimeProto ts)
    let (it, ts) ← match ts with
      | .word ".address_size" :: .word k :: ts => do pure (Top.addressSize (← natOf k), ts)
      | .word ".visible" :: .word ".entry" :: ts | .word ".weak" :: .word ".entry" :: ts | .word ".entry" :: ts => entry ts
      | .word ".func" :: _ | .word ".visible" :: .word ".func" :: _ | .word ".weak" :: .word ".func" :: _ =>
        throw "refused: .func (S:48558)"
      | ts@(.word _ :: _) => do let (dc, ts) ← declStmt ts; pure (.decl dc, ts)
      | _ => throw "a module item expected"
    pure (it :: (← go n ts))
  entry (ts : List Tok) : Except String (Top × List Tok) := do
    let .word nm :: .punct '(' :: ts := ts | throw ".entry NAME ( … )"
    let (ps, ts) ← match ts with | .punct ')' :: ts => pure ([], ts) | ts => paramsOf ts
    let (dirs, ts) ← dirsOf ts
    let .punct '{' :: ts := ts | throw s!"{nm}: a body expected"
    let (body, ts) ← bodyOf ts
    pure (.entry nm ps dirs body, ts)

end Lachesis.Front
