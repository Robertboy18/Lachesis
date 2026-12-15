import Proofs.Kit.Barriers.Program.WatchProof
import Proofs.Kit.Barriers.Visits.First

/-!
# A check that an intervening instruction is mandatory

Mark successors of any trigger, continuing through the code until a
cut. The proof accepts any closed overestimate of the marked set.
Guards on branches need no analysis.
-/

namespace Lachesis.Flow.Barriers

open Warp

structure Since where
  start : Line → Bool
  cut : Line → Bool

namespace Since

variable (h : Since) (code : List Line)

/-- Untrusted work list. A fuel limit affects only discovery. -/
def flood : Std.HashSet Nat := Id.run do
  let body := code.toArray
  let mut todo := code.zipIdx.flatMap fun (z,p) => if h.start z then succs p z.1 z.2 else []
  let mut seen : Std.HashSet Nat := ∅
  for _ in [:2 + code.length + code.foldl (fun n z => n + (succs 0 z.1 z.2).length*2) 0] do
    let p::ps := todo | break
    todo := ps
    if seen.contains p then continue
    seen := seen.insert p
    let some z := body[p]? | continue
    if !h.cut z then todo := succs p z.1 z.2 ++ todo
  return seen

def closed (seen : Std.HashSet Nat) :=
  code.zipIdx.all fun (z,p) =>
    !(h.start z || (seen.contains p && !h.cut z)) || (succs p z.1 z.2).all seen.contains

variable {h code} {seen : Std.HashSet Nat} {p q : Nat} {g : Guard Nat} {z : Instr Nat}

theorem next (ok : h.closed code seen) (line : code[p]? = some (g,z))
    (mark : h.start (g,z) ∨ p ∈ seen ∧ h.cut (g,z) = false)
    (succ : q ∈ succs p g z) : q ∈ seen := by
  have test := List.all_eq_true.mp ok _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have pass : (h.start (g,z) || (seen.contains p && !h.cut (g,z))) = true := by
    rcases mark with a | ⟨b,c⟩
    · simp [a]
    rw [Std.HashSet.mem_iff_contains.mp b,c]
    simp
  simp only [pass,Bool.not_true,Bool.false_or] at test
  exact Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp test q succ)

theorem along {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    (ok : h.closed e.code seen) (x : Tape e rs) {i j : Nat}
    (lt : i < j) (bound : j < rs.length) (line : e.code[(x.st i).pc]? = some (g,z))
    (trigger : h.start (g,z))
    (clear : ∀ {k v}, i < k → k < j → e.code[(x.st k).pc]? = some v → h.cut v = false) :
    (x.st j).pc ∈ seen := by
  induction j with
  | zero => omega
  | succ j ih =>
    have before := Nat.lt_of_succ_lt bound
    obtain ⟨_,g',z',here,facts⟩ := stepFacts (x.step (List.getElem?_eq_getElem before))
    apply next ok here
    · rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with eq|small
      · subst j
        cases line.symm.trans here
        exact .inl trigger
      exact .inr ⟨ih small before (fun a b line => clear a (Nat.lt_succ_of_lt b) line),
        clear small (Nat.lt_succ_self _) here⟩
    refine (nextPc_mem (facts.pc (x.fault_free bound))).resolve_right ?_
    obtain ⟨_,_,_,atNext,_⟩ := stepFacts (x.step (List.getElem?_eq_getElem bound))
    exact (List.getElem?_eq_some_iff.mp atNext).1.ne

theorem between {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    (ok : h.closed e.code seen) (x : Tape e rs) {i j : Nat}
    (lt : i < j) (bound : j < rs.length) (line : e.code[(x.st i).pc]? = some (g,z))
    (trigger : h.start (g,z)) (clear : (x.st j).pc ∉ seen) :
    ∃ k v, i < k ∧ k < j ∧ e.code[(x.st k).pc]? = some v ∧ h.cut v := by
  by_contra none
  apply clear (along ok x lt bound line trigger ?_)
  intro k v a b atK
  exact Bool.eq_false_of_not_eq_true fun cut => none ⟨k,v,a,b,atK,cut⟩

end Since

end Lachesis.Flow.Barriers

/-!
## Permission for a sparse post and for an allocator operation

Recheck operand reports at any PC reachable since a parity loop
without an unconditional rendezvous. The client identifies posts
that cannot finish a phase alone. Use the same reach analysis to
exclude a prior allocator operation on any path to a grant.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

def allocator : Instr Nat → Bool
  | .alloc .. | .dealloc .. | .relinquish => true
  | _ => false

def crossing : Since :=
  ⟨fun z => z.2 matches .waitLoop ..,fun z => z.1.isNone && z.2.mask.isSome⟩

def afterAllocator : Since := ⟨fun z => allocator z.2,fun _ => false⟩

structure Permissions where
  issuer : Nat
  inputs : List Inputs
  permitted : LocalWord → Upd → Bool

namespace Permissions

variable (a : Permissions)

def active (z : Instr Nat) : Option (List (Src Nat)) :=
  if allocator z then some []
  else (uses z).bind fun u => if u.report.isSome then some u.inputs else none

def accepts (z : Instr Nat) (args : List Nat) : Bool :=
  ((uses z).bind Uses.report).all fun f =>
    a.inputs.all fun inp => (f inp args).all fun ps => ps.all fun
      | .post w u => a.permitted w u
      | _ => true

def watch (open_ prior : Std.HashSet Nat) : Watch where
  sources := active
  allow role pc l args :=
    if allocator l.2 then
      role == a.issuer && (!(l.2 matches .alloc ..) || !prior.contains pc)
    else
      !open_.contains pc || a.accepts l.2 args

def test {Q : Type} (s : Description Q) (code : List Line) (fuel n : Nat) :=
  let open_ := crossing.flood code
  let prior := afterAllocator.flood code
  crossing.closed code open_ && afterAllocator.closed code prior &&
    (a.watch open_ prior).sweep s.crew code fuel s.control n

def Certified {Q : Type} (s : Description Q) (code : List Line) :=
  ∃ open_ prior, crossing.closed code open_ ∧ afterAllocator.closed code prior ∧
    (a.watch open_ prior).Covered s.crew code

theorem certified {Q : Type} {s : Description Q} {code : List Line} {fuel n}
    (h : a.test s code fuel n) : a.Certified s code := by
  obtain ⟨p,w⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨_,_,f,g,Watch.certified w⟩

end Permissions

end Lachesis.Flow.Barriers

/-!
## Recovering the contact of a particular posted event

Use its model name in the actual restriction. An arrival and a
unit completion are handled in the same way after this step.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {k m : Nat} {e : E}
  {v : String} {w : LocalWord} {u : Upd}

theorem Report.sentAt (valid : f.Valid runs name G)
    (here : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (con : contribution u) (byte : ∃ l, l ∈ LocalWord.fp v m w)
    (src : Chart.Source G t k e) (fp : G.fp e = LocalWord.fp v m w)
    (up : Update G e u) :
    Needed G name t k ∧ (k,.post w u) ∈ f.marks t := by
  obtain ⟨p,s,b,y,acc,_⟩ := up
  have event : G.upd? e = some u := by rw [Exec.upd?,acc]
  obtain ⟨t',n,w',lt,needed,mark,atE⟩ := event_record hn event (fun t n r hr use =>
    valid.emits t n r hr (valid.includes t n (List.getElem?_eq_some_iff.mp hr).1 use)) con
  have bound := valid.includes _ _ lt needed
  have atN := List.getElem?_eq_getElem lt
  obtain ⟨_,other,actual⟩ := ((valid.emits _ _ _ atN bound).sends _ _ mark).event hn atN atE
  obtain ⟨rfl,rfl⟩ := src.unique other
  obtain ⟨l,hl⟩ := byte
  rw [here] at actual
  have tag := LocalWord.apart hl (show l ∈ LocalWord.fp v t.1 w' by rw [←actual,fp]; exact hl)
  rw [tag.2]
  exact ⟨needed,Report.mem.mpr ⟨bound,List.mem_filter.mpr ⟨mark,rfl⟩⟩⟩

end Lachesis.Flow.Barriers

/-! ## Post permissions apply on any real tape -/

namespace Lachesis.Flow.Barriers.Permissions

open Exec.Protocol Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {k j : Nat}
  {w : LocalWord} {u : Upd} {a : Permissions} {inp : Inputs}
  {open_ prior : Std.HashSet Nat}

theorem sent (test : (a.watch open_ prior).Passes tape) (use : inp ∈ a.inputs)
    (lt : k < (runs t).length) (mem : (k,.post w u) ∈ contacts (tape t) inp 0 j)
    (exposed : ((tape t).st k).pc ∈ open_) : a.permitted w u := by
  obtain ⟨i,_,ps⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp ps
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have post := (List.mem_filter.mp hp).1
  cases obs : observe ((ℓ.prog d).env t) inp ((tape t).st i) with
  | none => simp [obs] at post
  | some xs =>
    rw [obs,Option.getD_some] at post
    obtain ⟨_,g,z,line,_⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem lt))
    obtain ⟨guard,report⟩ := signal_of_observe obs post line
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp report
    obtain ⟨f,hf⟩ : ∃ f, v.report = some f := by
      cases hfr : v.report with
      | none => simp [Uses.observe,hfr] at h; subst xs; contradiction
      | some f => exact ⟨_,rfl⟩
    let watch := a.watch open_ prior
    have proper : allocator z = false ∧ watch.request z = watch.sources z := by
      apply cases_report hv (by simp [hf])
        (goal := fun z => allocator z = false ∧ watch.request z = watch.sources z)
      all_goals intros; exact ⟨rfl,rfl⟩
    have wants : watch.request z = some v.inputs := by
      rw [proper.2]
      simp [watch,Permissions.watch,active,proper.1,hv,hf]
    obtain ⟨args,hargs,permitted⟩ := test lt line guard (by change (watch.request z).isNone = false; rw [wants]; rfl)
    change (watch.inputs z).mapM _ = some args at hargs
    rw [Watch.inputs,wants,Option.getD_some] at hargs
    rw [Uses.observe,hf] at h
    simp only [hargs,Option.bind_some] at h
    simp only [Permissions.watch,proper.1,Bool.false_eq_true,ite_false,Std.HashSet.mem_iff_contains.mp exposed,
      Bool.not_true,Bool.false_or,accepts,hv,Option.bind_some,hf,Option.all_some] at permitted
    have allowed := List.all_eq_true.mp permitted inp use
    rw [h,Option.all_some] at allowed
    exact List.all_eq_true.mp allowed _ post

end Lachesis.Flow.Barriers.Permissions
