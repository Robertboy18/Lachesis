import Proofs.Kit.Barriers.Walk.Recorded

/-! # Reading a whole itinerary in a lane of an execution -/

namespace Lachesis.Flow.Barriers.Walk.Recorder

open Exec.Protocol

variable {L Q K : Type} [DecidableEq L] [DecidableEq K] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Tape e rs} {p : Program} {w : Recorder} {r : Refinement Q K} {l : Lane Q}
  {need : K → K → List (Record Term)} {a : Point K} {as : List (Point K)} {stop fuel : Nat} {h : Frame}

/-- Stopping before a requested position shortens the log. Exiting
requires reaching every position on the path. -/
theorem traverse (hc : p.code = e.code.toArray) (hp : w.ready p) (hw : l.inp.window = e.window)
    (hl : x.Live stop) (hh : h.HoldsAt a.valuation e.start) (zero : a.index = 0)
    (first : l.last (r.project a) = false) (check : r.check (w.edge r l need p) fuel a.key h)
    (legal : (a::as).IsChain r.Legal)
    (data : (a::as).IsChain (r.Answers p l x stop))
    (finish : l.last (r.project (as.getLastD a))) :
    w.log x stop <+: script need a as ∧ (Exited e (x.st stop) → w.log x stop = script need a as) := by
  obtain ⟨T,start,next⟩ := Refinement.certificate check
  suffices paths : ∀ (as : List (Point K)) (a : Point K) (f : Frame) i xs, (a.key,f) ∈ T → i ≤ stop →
      Segment x l.inp 0 i xs → count r.word xs = a.index → f.HoldsAt a.valuation (x.st i) →
      (l.last (r.project a) → f.pc = e.code.length) →
      (a::as).IsChain r.Legal → (a::as).IsChain (r.Answers p l x stop) →
      l.last (r.project (as.getLastD a)) →
      let total := w.log x i ++ script need a as
      w.log x stop <+: total ∧ (Exited e (x.st stop) → w.log x stop = total) by
    simpa only [log,List.nil_append] using paths as a h 0 [] start (Nat.zero_le _) (.nil _) zero.symm
      (x.start.symm ▸ hh) (fun he => (Bool.false_ne_true (first.symm.trans he)).elim) legal data finish
  intro rest
  induction rest with
  | nil =>
    intro a f i xs _ le _ _ atI endp _ _ finish
    have pc := atI.1.trans (endp finish)
    have eq : i = stop := le.eq_or_lt.resolve_right fun lt => by
      have hv := x.step (List.getElem?_eq_getElem (lt.trans_le hl.1))
      simp [Valid,pc] at hv
    simp [script,eq]
  | cons b bs ih =>
    intro a f i xs mem le seg clock atI _ path replies finish
    obtain ⟨valid,tail⟩ := List.isChain_cons_cons.mp path
    obtain ⟨inputs,rem⟩ := List.isChain_cons_cons.mp replies
    obtain ⟨u,found,ok⟩ := next _ _ mem _ valid.1
    have ad : Admits x p (r.change a.key b.key).inputs l.inp a.valuation r.word 0 i stop := by
      intro j ys z part lt hit active mask k line hg
      apply inputs (seg.append part) lt hit active _ line hg
      rw [count_append,clock,Nat.zero_add]
    unfold edge at ok
    dsimp only at ok
    cases run : w.scan p (r.change a.key b.key).inputs l.inp r.word (l.last (r.label b.key))
        (p.code.size+1) f.pc (bank f.kept) 0 (need a.key b.key) with
    | error => simp [run] at ok
    | ok pair =>
      obtain ⟨v,n⟩ := pair
      rw [run] at ok
      dsimp only at ok
      split at ok
      · rename_i delta
        cases ok
        rw [← atI.1] at run
        rcases observed hc hp hw atI.2 hl le valid.2.2.1 ad run with
          ⟨j,ps,le,part,change,⟨pc,hold⟩,endp,eq⟩|early
        · have step : count r.word (xs ++ ps) = b.index := by
            rw [count_append,clock,← valid.2.1,← delta,← change,Nat.zero_add]
          have h := ih b _ j _ found le (seg.append part) step
            ⟨pc,Shift.transfer (s := r.change a.key b.key) valid.2.2.2 hold⟩ endp tail rem (by rw [List.getLastD_cons] at finish; exact finish)
          simpa only [script,eq,List.append_assoc] using h
        simp only [script,← List.append_assoc]
        exact ⟨early.2.trans (List.prefix_append ..),fun done => (early.1 done).elim⟩
      contradiction

end Lachesis.Flow.Barriers.Walk.Recorder
