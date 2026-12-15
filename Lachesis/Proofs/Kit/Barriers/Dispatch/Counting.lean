import Proofs.Kit.Barriers.Walk.Delivery

/-! # Distinct visits to a reply load have distinct turns -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Exec.Protocol Walk

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Tape e rs} {inp : Inputs}
  {box : Mailbox} {n : Nat} {l : Line} {w : LocalWord}

/-- A consumer keeps the current work number up to and including
the next input. Only an actual load changes it. -/
def current (x : Tape e rs) (inp : Inputs) (w : LocalWord) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if e.code[(x.st n).pc]?.any reader then acquires x inp w n else current x inp w n

private theorem count_next (x : Tape e rs) (inp : Inputs) (w : LocalWord) (n : Nat) :
    acquires x inp w (n+1) =
      acquires x inp w n + ((signals ((observe e inp (x.st n)).getD [])).filter (waitsOn w)).length := by
  simp only [acquires,contacts,Nat.sub_zero]
  rw [← List.range'_append_1]
  simp [List.filter_map,Function.comp_def]

private theorem upper (x : Tape e rs) (inp : Inputs) (w : LocalWord) (n : Nat) :
    current x inp w n ≤ acquires x inp w n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [current,count_next]; split <;> omega

private theorem observed {g i ps}
    (seen : observe e inp (x.st n) = some ps) (site : e.code[(x.st n).pc]? = some (g,i))
    (label : prior e.code (g,i)) (check : box.Scanned inp.base x) (bound : n < rs.length) :
    reader (g,i) = false ∧ ∃ b, ps = [.wait (.mb box.full) (some b)] := by
  have shape : ∃ d a ph q body p pos hint, (g,i) =
      (none,Instr.waitLoop .acquire .cta d a ph q body p pos hint) ∧ a ∈ targets e.code := by
    simp only [prior] at label
    split at label
    · exact ⟨_,_,_,_,_,_,_,_,by assumption,List.contains_iff_mem.mp label⟩
    contradiction
  obtain ⟨d,a,ph,q,body,p,pos,hint,eq,hit⟩ := shape
  cases eq
  have addr := check.values bound site a (inp.base+box.full) (by simp [questions,hit])
  refine ⟨rfl,?_⟩
  simp only [observe,site,Guard.eval,Option.bind_eq_bind,Option.bind_some,
    Bool.not_true,Bool.false_eq_true,ite_false] at seen
  obtain ⟨u,used,answer⟩ := Option.bind_eq_some_iff.mp seen
  have ok := Option.eq_some_of_filter_eq_some answer
  simp only [uses,port,Option.bind_eq_bind,Option.bind_eq_some_iff] at used
  obtain ⟨z,good,used⟩ := used
  split at good <;> try contradiction
  split at good <;> try contradiction
  cases good
  cases used
  rename_i heq _
  cases heq
  simp only [Uses.observe,onAddress,List.mapM_cons,List.mapM_nil,addr,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,rest⟩ := ok
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  obtain ⟨_,_,_,_,h⟩ := rest
  exact ⟨_,by simpa using h.symm⟩

theorem advance (scan : box.Scanned inp.base x) (seen : ∃ ps, Segment x inp 0 rs.length ps)
    (lt : n < rs.length) (line : e.code[(x.st n).pc]? = some l) (read : reader l) :
    current x inp (.mb box.full) n < current x inp (.mb box.full) (n+1) ∧
      current x inp (.mb box.full) (n+1) = turn x inp (.mb box.full) n + 1 := by
  obtain ⟨m,rfl,g,i,site,mark⟩ := previous (x := x) scan.wait lt line read
  have hm := Nat.lt_of_succ_lt lt
  obtain ⟨_,seg⟩ := seen
  obtain ⟨xs,found⟩ := seg.nth (Nat.zero_le m) hm
  obtain ⟨no,b,rfl⟩ := observed found site mark scan hm
  have hi := upper x inp (.mb box.full) m
  rw [turn_eq x inp lt,current,current,count_next]
  simp only [line,site,Option.any_some,read,no,Bool.false_eq_true,ite_true,ite_false,
    found,Option.getD_some,signals]
  simp [waitsOn]
  omega

end Lachesis.Flow.Barriers.Mailbox
