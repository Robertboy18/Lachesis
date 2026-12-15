import Proofs.Kit.Realizable.Base
import Proofs.Kit.Realizable.Values

/-!
# Serial reads and writes

Store the footprint and value of the last write at each location. The
identity of that write can wait until the execution has been assembled.
A choice works for any sources giving these same observations. An empty
footprint has no sources, so `Exec.Returns`' bound leaves it only zero.
-/

namespace Lachesis.Realizable

open Front

namespace Mem

def Ok (M : Mem) : Prop := ∀ l, (M l).1.Nodup

def put (M : Mem) (fp : List Loc) (v : Val) : Mem :=
  fun l => if l ∈ fp then (fp, v) else M l

theorem Ok.put {M : Mem} (h : M.Ok) {fp : List Loc} (nd : fp.Nodup) (v : Val) :
    (M.put fp v).Ok := by
  intro l
  unfold Mem.put
  split
  · exact nd
  · exact h l

/-- A choice is a return for every realization of the last writes. -/
def Read (d : KDecoded) (M : Mem) (fp : List Loc) (v : Val) : Prop :=
  ∀ {T E : Type} [DecidableEq T] (G : Exec (ids T Nat Nat Loc) E) (src : E → Loc → Prop),
    G.space = d.V.spaceOf →
    (∀ w l, src w l → l ∈ fp ∧ (G.fp w, G.wv w) = M l) →
    (∀ l ∈ fp, ∃ w, src w l) →
    G.Returns src fp v

end Mem

/-- Resolve the copy's index in its unit before the unit gets a name. -/
def unitRead (bs : List (Access Loc Nat .unit)) (n : Nat) : Val :=
  ((bs[n]?).bind (·.op.rv?)).getD (.num 0)

def writeVal {R : Type} {p : Perf} (read : R → Val) : Op R p → Val
  | .write _ n => .num n
  | .fresh c => .mbar (MbState.fresh c.1)
  | .rmw _ u _ v => (u.eval v).getD v
  | .copy s => read s
  | _ => .num 0

/-- Exactly the projections relevant to checking an access in order. -/
structure Effect where
  fp : List Loc
  rv : Option Val
  wv : Option Val
  wait : Prop

def effect {R : Type} {p : Perf} (read : R → Val) (a : Access Loc R p) : Effect :=
  ⟨a.fp, a.op.rv?, if a.op.writes then some (writeVal read a.op) else none,
    a.op.blocks → a.op.answers⟩

def Effect.Ok (d : KDecoded) (M : Mem) (e : Effect) : Prop :=
  (∀ v, e.rv = some v → Mem.Read d M e.fp v) ∧ e.wait

def Effect.advance (M : Mem) (e : Effect) : Mem :=
  match e.wv with
  | none => M
  | some v => M.put e.fp v

def Scan (d : KDecoded) : Mem → List Effect → Prop
  | _, [] => True
  | M, e :: es => e.Ok d M ∧ Scan d (e.advance M) es

def ownStep : Ev Loc → Option Effect
  | .acc a => some (effect Empty.elim a)
  | _ => none

/-- Scan each rank tier in position order, with or without the position labels. -/
def byTier {α : Type} (access : α → Access Loc Nat .unit) (xs : List α) : List α :=
  (List.range 4).flatMap fun k => xs.filter fun x => Real.tier (access x) == k

theorem mem_byTier {α : Type} {access : α → Access Loc Nat .unit} {xs : List α} {x : α} :
    x ∈ byTier access xs ↔ x ∈ xs := by
  simp [byTier, Real.tier_lt]

def unitSteps (bs : List (Access Loc Nat .unit)) : List Effect :=
  (byTier id bs).map (effect (unitRead bs))

def steps (r : StepOut Loc) := r.unit.flatMap unitSteps ++ r.own.flatten.filterMap ownStep

/-- Records with units have only issues at stage zero. All accesses of
the units precede the first thread access in the order used here. -/
def Serial (d : KDecoded) (M : Mem) (r : StepOut Loc) := Scan d M (steps r)

/-! ## Scheduling a record one stage at a time

The number of stages includes those with no access. Work accompanies
stage zero throughout. -/

variable {d : KDecoded} {M : Mem} {xs ys : List Effect}

theorem scan_append : Scan d M (xs ++ ys) ↔ Scan d M xs ∧ Scan d (xs.foldl Effect.advance M) ys := by
  induction xs generalizing M with
  | nil => simp [Scan]
  | cons e xs ih => simp only [List.cons_append,Scan,ih,List.foldl_cons,and_assoc]

theorem Scan.append (hx : Scan d M xs) (hy : Scan d (xs.foldl Effect.advance M) ys) :
    Scan d M (xs ++ ys) := scan_append.mpr ⟨hx,hy⟩

def stages (r : StepOut Loc) : List (List Effect) :=
  match r.own with
  | [] => []
  | row :: rows => (r.unit.flatMap unitSteps ++ row.filterMap ownStep) ::
      rows.map (·.filterMap ownStep)

def beforeStage (r : StepOut Loc) (k : Nat) := ((stages r).take k).flatten

def Stalled (d : KDecoded) (M : Mem) (r : StepOut Loc) (k : Nat) : Prop :=
  ∃ (a : Access Loc Empty .thread) (v : Val), r.own[k]? = some [.acc a] ∧ a.op.blocks ∧ a.fp ≠ [] ∧
    Mem.Read d M a.fp v ∧ (a.op.withVal v).answers = false

/-! ## Choices from the latest writes

Pack the observed slices into a number below the footprint's total width, as
`Exec.Returns` bounds a read's number. The proofs consume no event identities,
even when an address occurs twice in a read. -/

namespace Mem

variable {fp : List Loc} {k : Nat} {v : Val} {l : Loc}

theorem read_obj (hl : l ∈ fp) (ho : (M l).2.obj) : Read d M fp (M l).2 := by
  intro T E _ G src _ given total
  obtain ⟨w,hw⟩ := total l hl
  have he : G.wv w = (M l).2 := congrArg Prod.snd (given w l hw).2
  rw [← he]
  exact Real.returns_obj hw (by rwa [he])

theorem read_num (ne : fp ≠ []) (nd : fp.Nodup) {n : Nat}
    (hb : n < 2 ^ (fp.map fun l => (d.V.spaceOf l).bits).sum)
    (whole : ∀ l ∈ fp, M l = (fp,.num n)) : Read d M fp (.num n) := by
  intro T E _ G src hsp given _
  refine Real.returns_all (fun w l hw => ?_) nd ne (by rw [hsp]; exact hb)
  obtain ⟨hl,he⟩ := given w l hw
  exact Prod.mk.inj (he.trans (whole l hl))

/-- Read a specified slice, using zero for leftovers. -/
def digit (M : Mem) (k : Nat) (l : Loc) : Nat :=
  ((M l).2.part k ((M l).1.idxOf l)).getD 0

theorem digit_num {n i : Nat} (k : Nat) (nd : fp.Nodup)
    (he : M l = (fp,.num n)) (hl : fp[i]? = some l) :
    M.digit k l = bits n (k * i) k := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hl
  rw [digit, he]
  simp only [← e, nd.idxOf_getElem i hi, Val.part, Option.getD_some]

/-- Fix the choices at every byte, packed into a number below the footprint's total width
(`Exec.Returns` bounds a read's number, so an unsplit value's high bits are dropped). -/
theorem pick_num (h : M.Ok) (width : ∀ l ∈ fp, (d.V.spaceOf l).bits = k)
    (obj : ¬∃ l ∈ fp, (M l).2.obj) :
    ∃ n, Read d M fp (.num n) ∧ ∀ i l, fp[i]? = some l → M.digit k l = bits n (k * i) k := by
  classical
  let y := (fp.map (M.digit k)).foldr (fun w n => w + 2 ^ k * n) 0
  have digitlt (z) (hz : z ∈ fp.map (M.digit k)) : z < 2 ^ k := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    unfold digit
    cases (M a).2 <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _
  have hy (i l) (hi : fp[i]? = some l) : M.digit k l = bits y (k * i) k := by
    refine (slice k (fp.map (M.digit k)) digitlt i _ ?_).symm
    rw [List.getElem?_map,hi,Option.map_some]
  have ybound : y < 2 ^ (fp.map fun l => (d.V.spaceOf l).bits).sum := by
    rw [width_sum width]
    have := pack_lt k (fp.map (M.digit k)) digitlt
    rwa [List.length_map] at this
  refine ⟨y,?_,hy⟩
  intro T E _ G src space given _
  have no (w l) (hs : src w l) : (G.wv w).obj = false := by
    have he : G.wv w = (M l).2 := congrArg Prod.snd (given w l hs).2
    rw [he]
    exact Bool.eq_false_iff.mpr (fun ho => obj ⟨_,(given w l hs).1,ho⟩)
  refine ⟨fun ⟨w,l,hs,ho⟩ => (by rw [no _ _ hs] at ho; cases ho),
    fun _ => ⟨⟨y,rfl,by rw [space]; exact ybound⟩,?_⟩⟩
  intro w l i j x hs hi hj hx
  have ⟨hl,he⟩ := given w l hs
  have hw : (G.space l).bits = k := by rw [space]; exact width _ hl
  have hf : G.fp w = (M l).1 := congrArg Prod.fst he
  have hv : G.wv w = (M l).2 := congrArg Prod.snd he
  rw [hf] at hj
  rw [hw,hv] at hx
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hj
  have hidx : (M l).1.idxOf l = j := by
    exact (congrArg (List.idxOf · (M l).1) eq.symm).trans ((h l).idxOf_getElem j hj)
  rw [hw,Val.part,← hy i l hi,digit,hidx,hx,Option.getD_some]

theorem read_exists (h : M.Ok) (width : ∀ l ∈ fp, (d.V.spaceOf l).bits = k) :
    ∃ v, Read d M fp v := by
  by_cases obj : ∃ l ∈ fp, (M l).2.obj
  · obtain ⟨l,hl,ho⟩ := obj
    exact ⟨_,read_obj hl ho⟩
  obtain ⟨n,hr,_⟩ := pick_num h width obj
  exact ⟨_,hr⟩

/-- Reads depend only on the observed locations. -/
theorem Read.congr {N : Mem} (h : Read d M fp v) (eq : ∀ l ∈ fp, M l = N l) : Read d N fp v := by
  intro T E _ G src hs given total
  refine h G src hs (fun w l hw => ?_) total
  obtain ⟨hl,he⟩ := given w l hw
  exact ⟨hl, he.trans (eq l hl).symm⟩

end Mem

end Lachesis.Realizable
