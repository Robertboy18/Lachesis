import Proofs.Kit.Barriers.Walk.Record

/-! # Observations made by a finite traversal of the active instructions -/

namespace Lachesis.Flow.Barriers.Walk.Recorder

open Exec.Protocol

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {s : State} {ρ : Valuation} {p : Program} {w : Recorder} {inp : Inputs} {b : Bank}
  {i j n stop fuel k : Nat} {xs ys : List (Record Term)} {a : InputsAt} {word : LocalWord}
  {last : Bool} {h : Frame}

theorem unchanged (ok : w.ready p)
    (quiet : ∀ k, i ≤ k → k < j → ∃ u, p.sites[(x.st k).pc]? = some u ∧ u.active = false)
    (le : i ≤ j) : w.log x j = w.log x i := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    obtain ⟨u,hu,no⟩ := quiet j le (Nat.lt_succ_self _)
    rw [log,ih (fun k lo hi => quiet k lo (Nat.lt_succ_of_lt hi))]
    simp [sample,silent ok hu no]

private theorem read_terms (hw : inp.window = e.window) (hb : Holds ρ b s)
    {srcs : List (Src Nat)} {ts : List Term}
    (h : (srcs.mapM (read id inp.window b)).bind (List.mapM id) = some ts) :
    srcs.mapM (s.val e) = some (ts.map (Term.eval ρ)) := by
  rw [hw] at h
  obtain ⟨vs,hv,ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns,hn,he⟩ := hb.reads (e := e) (fun _ => rfl) hv
  rw [hn,values_eq he ht]

theorem recorded (hc : p.code = e.code.toArray) (hw : inp.window = e.window)
    (hb : Holds ρ b s) (ok : w.record p inp b s.pc xs = .ok ys) :
    xs.map (Record.eval ρ) = (w.sample e s).toList ++ ys.map (Record.eval ρ) := by
  unfold record at ok
  cases marked : w.keep s.pc with
  | false => simp [marked] at ok; simp [sample,marked,ok]
  | true =>
    simp only [marked,ite_true,hc,List.getElem?_toArray] at ok
    cases ln : e.code[s.pc]? with
    | none => simp [ln] at ok
    | some l =>
      obtain ⟨g,z⟩ := l
      rw [ln] at ok
      dsimp only at ok
      cases test : branch b g with
      | none => simp [test] at ok
      | some v =>
        have yes := hb.branch e test
        rw [test] at ok
        cases v with
        | false =>
          cases xs with
          | nil => contradiction
          | cons y ys' =>
            simp only [Bool.false_eq_true,ite_false] at ok
            split at ok
            · rename_i eq
              cases ok
              simp [Record.eval,sample,marked,ln,yes,eq]
            contradiction
        | true =>
          simp only [ite_true] at ok
          cases hn : ((w.inputs s.pc z).mapM (read id inp.window b)).bind (List.mapM id) with
          | none => simp [hn] at ok
          | some ns =>
            rw [hn] at ok
            cases xs with
            | nil => contradiction
            | cons y ys' =>
              dsimp only at ok
              split at ok
              · rename_i eq
                cases ok
                simp [Record.eval,sample,marked,ln,yes,eq,read_terms hw hb hn]
              contradiction

/-- A complete traversal gives an exact suffix of the log. If the tape
ended early it gives only a prefix, and that last state has not exited. -/
def Observed (w : Recorder) (x : Tape e rs) (inp : Inputs) (ρ : Valuation) (word : LocalWord)
    (i stop n k : Nat) (last : Bool) (h : Frame) (xs : List (Record Term)) :=
  (∃ j ps, j ≤ stop ∧ Segment x inp i j ps ∧ n + count word ps = k ∧
    h.HoldsAt ρ (x.st j) ∧ (last → h.pc = e.code.length) ∧ w.log x j = w.log x i ++ xs.map (Record.eval ρ)) ∨
  (¬Exited e (x.st stop) ∧ w.log x stop <+: w.log x i ++ xs.map (Record.eval ρ))

variable [DecidableEq L]

theorem observed (hc : p.code = e.code.toArray) (hp : w.ready p) (hw : inp.window = e.window)
    (hb : Holds ρ b (x.st i)) (hl : x.Live stop) (hi : i ≤ stop)
    (good : Rules.Correct ρ a.rules) (ad : Admits x p a inp ρ word n i stop)
    (ok : w.scan p a inp word last fuel (x.st i).pc b n xs = .ok (h,k)) :
    w.Observed x inp ρ word i stop n k last h xs := by
  induction fuel generalizing i b n xs with
  | zero => contradiction
  | succ fuel ih =>
    rw [scan] at ok
    split at ok
    · rename_i endp
      simp only [Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true'] at endp
      cases ok
      refine .inl ⟨i,[],hi,.nil _,by simp [count],⟨rfl,retain_holds hb (fun _ _ => rfl)⟩,?_,by simp [endp.1]⟩
      simp [endp.2]
    cases hs : p.sites[(x.st i).pc]? with
    | none => simp [hs] at ok
    | some z =>
      obtain ⟨j,le,_,seg,eq,quiet,regs,atJ⟩ :=
        through (inp := inp) hc (Bool.and_eq_true_iff.mp hp).1 hl hi hs
      have same := unchanged hp quiet seg.le
      rcases atJ with ⟨rfl,openAt⟩|⟨lt,pc,u,hu,on⟩
      · exact .inr ⟨openAt,by rw [same]; exact List.prefix_append ..⟩
      let v := if z.active then b else bank (retain p z.next b)
      have holds : Holds ρ v (x.st j) := by
        dsimp only [v]
        split
        · rw [eq (by assumption)]; exact hb
        exact retain_holds hb regs
      rw [hs] at ok
      cases take : w.record p inp v z.next xs with
      | error => simp [v,take] at ok
      | ok ys =>
        simp only [show (if z.active then b else bank (retain p z.next b)) = v from rfl,take] at ok
        cases act : select p a inp v z.next n with
        | error => simp [act] at ok
        | ok tick =>
          rw [act] at ok
          rw [← pc] at take act hu
          have step := x.step (List.getElem?_eq_getElem (lt.trans_le hl.1))
          have returns : Returns a ρ e inp n (x.st j) (x.st (j+1)) := by
            intro g i line take
            simpa [count] using ad seg lt hu on line take
          obtain ⟨obs,next,kept,exit⟩ := selected hc hw holds step (hl.earlier lt).2 good returns act
          have head : Segment x inp i (j+1) tick.got :=
            by simpa using seg.append (Segment.single (lt.trans_le hl.1) obs)
          have append : w.log x i ++ xs.map (Record.eval ρ) = w.log x (j+1) ++ ys.map (Record.eval ρ) := by
            rw [log,same,recorded hc hw holds take,List.append_assoc]
          dsimp only at ok
          split at ok
          · rename_i done
            split at ok
            · rename_i complete
              simp only [Bool.and_eq_true,List.isEmpty_iff] at complete
              cases ok
              refine .inl ⟨_,_,lt,head,rfl,⟨exit done,holds_bank (by simp)⟩,?_,?_⟩
              · simp [hc]
              rw [append,complete.2,List.map_nil,List.append_nil]
            contradiction
          rw [← next] at ok
          rcases ih kept lt (ad.more head) ok with ⟨m,ps,le,rest,clock,endp,out,logEq⟩|early
          · exact .inl ⟨_,_,le,head.append rest,by rw [count_append,← Nat.add_assoc,clock],
              endp,out,logEq.trans append.symm⟩
          exact .inr ⟨early.1,append.symm ▸ early.2⟩

end Lachesis.Flow.Barriers.Walk.Recorder
