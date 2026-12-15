import Proofs.Kit.Barriers.Asserts.Intervals

/-! # The invariant at a checked instruction, including at the end of a prefix -/

namespace Lachesis.Flow.Barriers.Walk.Intervals

variable {K L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {w : Intervals K} {p : Program} {inp : Inputs} {h : Frame} {x : Tape e rs}
  {n : Nat} {g : Guard Nat} {i : Instr Nat} {z : Site} {s : State}

/-- A client indexes each actual interval. Numbers strictly increase at
inputs and need not be consecutive. -/
structure Assignment (K : Type) where
  number : Nat → Nat
  label : Nat → K
  value : Nat → Valuation

structure Facts (w : Intervals K) (p : Program) (inp : Inputs) (h : Frame) (x : Tape e rs)
    (a : Assignment K) : Prop where
  code : p.code = e.code.toArray
  ready : w.ready p e.code
  supported : ∀ {g i}, (g,i) ∈ e.code → ∃ u, uses i = some u
  window : inp.window = e.window
  first : a.label (a.number 0) = w.first
  entry : h.HoldsAt (a.value (a.number 0)) e.start
  change : ∀ {n g i}, n < rs.length → e.code[(x.st n).pc]? = some (g,i) →
    if w.split i then
      g = none ∧ a.number n < a.number (n+1) ∧ a.label (a.number (n+1)) ∈ w.labels ∧
      ∀ d, w.stable d → a.value (a.number n) d = a.value (a.number (n+1)) d
    else a.number n = a.number (n+1)
  correct : ∀ n, n ≤ rs.length → Rules.Correct (a.value (a.number n)) (w.external (a.label (a.number n))).rules
  supplied : ∀ {n g i z}, n < rs.length → (x.st (n+1)).fault = false →
    e.code[(x.st n).pc]? = some (g,i) → p.sites[(x.st n).pc]? = some z → z.active →
    g.eval e (x.st n) = some true →
    Data (w.external (a.label (a.number (n+1)))) (a.value (a.number (n+1))) e inp 0 (x.st n) i (x.st (n+1))

def Observes (w : Intervals K) (e : Env Nat L) (s : State) : Prop :=
  ∃ g i, e.code[s.pc]? = some (g,i) ∧ g.eval e s = some true ∧ (w.sources i).isSome

theorem visible {line : Line} (query : w.split line.2 ∨ (w.sources line.2).isSome)
    (hp : w.ready p e.code) (site : e.code[s.pc]? = some line)
    (atZ : p.sites[s.pc]? = some z) : z.active := by
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 _
    (List.mk_mem_zipIdx_iff_getElem?.mpr site)
  simp only [atZ,Option.any_some,watch,Bool.or_eq_true,Option.isNone_iff_eq_none] at test
  split at test
  · simpa using test
  exact test.resolve_left (Option.isSome_iff_ne_none.mp (query.resolve_left (by assumption)))

theorem recordZero_valid {b : Bank} {ρ : Valuation} {u : Bool} {zs : List Term}
    (hb : Holds ρ b s) (known : ∀ t ∈ zs, t.eval ρ = 0)
    (hg : g.eval e s = some u) :
    ∀ t ∈ recordZero b g u zs, t.eval ρ = 0 := by
  rcases g with _ | ⟨d,test⟩
  · exact known
  simp only [recordZero]
  split
  · rename_i off
    cases hr : b[d]? with
    | none => exact known
    | some term =>
      cases term with
      | none => exact known
      | some t =>
        obtain ⟨v,get,fit⟩ := hb hr
        have zero : v = 0 := by
          by_contra ne
          simp [Guard.eval,TState.val,get] at hg
          cases u <;> cases test <;> simp_all
        intro j mem
        change j ∈ (if zs.contains t then zs else t :: zs) at mem
        by_cases hz : zs.contains t
        · exact known j (by rwa [ite_eq_left hz] at mem)
        rw [ite_eq_right hz] at mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact (fits_term.mp fit).trans zero
        exact known _ tail
  exact known

variable [DecidableEq K] {a : Assignment K} {S : Space K}

def Recorded (w : Intervals K) (a : Assignment K) (x : Tape e rs) (n : Nat) (used : List Nat) :=
  ∀ j, j < n → w.Observes e (x.st j) →
    a.number j < a.number n ∨ (a.number j = a.number n ∧ (x.st j).pc ∈ used)

def Reached (w : Intervals K) (p : Program) (S : Space K) (a : Assignment K) (x : Tape e rs) (n : Nat) :=
  ∃ b prior zs used, Holds (a.value (a.number n)) b prior ∧
    (∀ d ∈ (p.sites[Watch.next p (x.st n).pc]?.getD {}).live, (x.st n).regs d = prior.regs d) ∧
    (∀ t ∈ zs, t.eval (a.value (a.number n)) = 0) ∧ w.Recorded a x n used ∧
    Snapshot.mk (trimmed p (x.st n).pc b) (a.label (a.number n)) zs used ∈ S

theorem Reached.here (r : w.Reached p S a x n) (F : w.Facts p inp h x a)
    (c : w.closed p inp h S) (site : e.code[(x.st n).pc]? = some (g,i))
    (atZ : p.sites[(x.st n).pc]? = some z) (act : z.active) :
    ∃ bs zs used, Holds (a.value (a.number n)) (bank bs) (x.st n) ∧
      (∀ t ∈ zs, t.eval (a.value (a.number n)) = 0) ∧ w.Recorded a x n used ∧
      let snap := Snapshot.mk ⟨(x.st n).pc,bs⟩ (a.label (a.number n)) zs used
      w.accepts inp snap g i ∧ ∀ m ∈ w.options p inp snap g i, m ∈ S := by
  obtain ⟨b,before,zs,used,good,base,witness,past,mem⟩ := r
  have eq : Watch.next p (x.st n).pc = (x.st n).pc := by
    simp [Watch.next,atZ,at_active F.code (Bool.and_eq_true_iff.mp F.ready).1 site atZ act]
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 _
    (Std.HashSet.mem_toList.mpr mem)
  refine ⟨retain p (Watch.next p (x.st n).pc) b,zs,used,retain_holds good base,witness,past,?_⟩
  simpa only [trimmed,eq,F.code,List.getElem?_toArray,site,Bool.and_eq_true,
    List.all_eq_true,Std.HashSet.mem_iff_contains] using hv

end Lachesis.Flow.Barriers.Walk.Intervals
