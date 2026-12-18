import Proofs.Kit.Barriers.Dispatch.History
import Proofs.Kit.Barriers.Visits.Stream

/-! # The ordinal of the response read on an ordinary tape -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Exec.Protocol Front Prog Walk

variable {m : Monitor} {q : Cursor} {a : Signal} {g : Guard Nat} {i : Instr Nat}
  {e : Env Nat Loc} {s s' : State} {r : StepOut Loc} {inp : Inputs}
  {w : Nat}

theorem wait_at {get : Src Nat → Option Nat} {dst addr ph bit body p pos hint}
    (diff : m.full ≠ m.empty)
    (sig : m.signal q (g,.waitLoop .acquire .cta dst addr ph bit body p pos hint) get = some a)
    (ready : get addr = some m.full) : a = .wait true := by
  let P := fun (z : Line) (b : Signal) =>
    z.2 = .waitLoop .acquire .cta dst addr ph bit body p pos hint → b = .wait true
  refine signal_cases (P := P) sig ?_ ?_ ?_ ?_ ?_ rfl
  · rintro ⟨g,x⟩ vs hx ok eq
    dsimp only at eq
    subst x
    simp [Writers.inputs,Watch.shared,List.mapM_cons,ready] at hx
    subst vs
    simp [Band.allow,Band.permitted,Band.outside,band] at ok
    omega
  · intro _ _ _ _ _ eq; contradiction
  · intro _ _ _ _ _ _ _ _ eq; contradiction
  · intro _ _ _ _ eq; contradiction
  intro _ _ _ _ f _ read _ _ eq
  cases eq
  cases f
  · exact (diff (Option.some.inj (ready.symm.trans read))).elim
  rfl

theorem Label.wait {dst addr ph bit body p pos hint} (tag : Label m e s r s' q a)
    (valid : Valid e s r s') (diff : m.full ≠ m.empty)
    (line : e.code[s.pc]? = some (none,.waitLoop .acquire .cta dst addr ph bit body p pos hint))
    (ready : s.val e addr = some m.full) : a = .wait true := by
  cases tag with
  | skipped atPc no _ => cases atPc.symm.trans line; cases no
  | missed no _ => exact (no.2 _ _ valid).elim
  | taken atPc _ sig _ =>
    cases atPc.symm.trans line
    exact wait_at diff sig ready

theorem Label.arrive (tag : Label m e s r s' q .ack) :
    ∃ dst addr k tx, e.code[s.pc]? =
      some (none,.arrive (.strong (.relaxed,.release) .cta) .cluster dst addr k tx) := by
  cases tag with
  | taken line _ sig _ =>
    let goal := fun z (a : Signal) => a = .ack → e.code[s.pc]? = some z →
      ∃ dst addr k tx, e.code[s.pc]? =
        some (none,.arrive (.strong (.relaxed,.release) .cta) .cluster dst addr k tx)
    refine signal_cases (P := goal) sig ?_ ?_ ?_ ?_ ?_ rfl line
    · intro _ _ _ _ eq; contradiction
    · intro _ _ _ _ _ eq; contradiction
    · intro _ _ _ _ _ _ _ _ _ h; exact ⟨_,_,_,_,h⟩
    · intro _ _ _ _ eq; contradiction
    · intro _ _ _ _ _ _ _ _ _ eq; contradiction

private theorem address (line : e.code[s.pc]? = some (g,i))
    (ne : bump e inp (.mb w) s ≠ 0) :
    ∃ dst addr bit hint, i = .waitLoop .acquire .cta dst addr .parity bit [] dst false hint ∧
      s.val e addr = some (inp.base+w) := by
  obtain ⟨dst,x,b,hint,rfl⟩ := bump.nonzero line ne
  refine ⟨_,_,_,_,rfl,?_⟩
  cases obs : observe e inp s with
  | none => simp [bump,obs,signals] at ne
  | some xs =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _
      (show (signals xs).filter (waitsOn (.mb w)) ≠ [] from fun eq => ne (by simp [bump,obs,eq]))
    obtain ⟨hp,hw⟩ := List.mem_filter.mp hp
    have mem := (List.mem_filter.mp hp).1
    have rep := (signal_of_observe obs mem line).2
    simp only [reports,uses,port,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Uses.observe,onAddress] at rep
    obtain ⟨ns,hn,h⟩ := Option.bind_eq_some_iff.mp rep
    obtain ⟨k,y,hx,_,rfl⟩ := Warp.mapM_two hn
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨⟨⟩,hle,_,_,rfl⟩ := h
    cases List.mem_singleton.mp mem
    simp [waitsOn] at hw
    rw [hx]
    have := (Option.guard_eq_some' _).mp hle
    congr 1
    omega

theorem Label.bump_eq {unused : LocalWord} (tag : Label m e s r s' q a) (hv : Valid e s r s')
    (diff : m.full ≠ m.empty) (full : m.full = inp.base+w)
    (src : inp.source = requestSources (.mb w) unused) :
    bump e inp (.mb w) s = (a == .wait true).toNat := by
  cases tag with
  | skipped line no _ => simp [bump,observe,line,no,signals]; rfl
  | missed no _ => exact (no.2 _ _ hv).elim
  | @taken a g i line on sig _ =>
    by_cases yes : a = .wait true
    · subst a
      let goal := fun z (a : Signal) => a = .wait true → e.code[s.pc]? = some z → bump e inp (.mb w) s = 1
      change bump e inp (.mb w) s = 1
      refine signal_cases (P := goal) sig ?_ ?_ ?_ ?_ ?_ rfl line
      · intro _ _ _ _ eq; contradiction
      · intro _ _ _ _ _ eq; contradiction
      · intro _ _ _ _ f _ _ _ eq; cases f <;> contradiction
      · intro _ _ _ _ eq; contradiction
      intro dst x b hint f _ hx hb _ eq code
      cases eq
      rw [full] at hx
      cases ho : q.odd <;>
        simp [bump,observe,code,Guard.eval,uses,port,Uses.checked,Uses.observe,onAddress,
          List.mapM_cons,hx,hb,ho,src,signals,waitsOn,guard,Option.filter,requestSources]
    simp only [beq_eq_false_iff_ne.mpr yes,Bool.toNat_false]
    by_contra ne
    obtain ⟨dst,x,b,hint,rfl,hx⟩ := address line ne
    exact yes (wait_at diff sig (by rw [full]; exact hx))

theorem count_eq {rs : List (StepOut Loc)} {x : Tape e rs} {qs : Nat → Cursor} {act : Nat → Signal}
    {unused : LocalWord}
    (steps : ∀ {j r}, rs[j]? = some r → Label m e (x.st j) r (x.st (j+1)) (qs j) (act j))
    (diff : m.full ≠ m.empty) (full : m.full = inp.base+w)
    (src : inp.source = requestSources (.mb w) unused) {j} (bound : j ≤ rs.length) :
    Turns.count act j = acquires x inp (.mb w) j := by
  induction j with
  | zero => simp [Turns.count,acquires,contacts]
  | succ j ih =>
    have hit := List.getElem?_eq_getElem (show j < rs.length from bound)
    rw [Turns.count,acquires_succ,(steps hit).bump_eq (x.step hit) diff full src,ih (by omega)]

theorem wait_before {rs : List (StepOut Loc)} {x : Tape e rs} {qs : Nat → Cursor} {act : Nat → Signal}
    {box : Mailbox} {base j l h : Nat} {addr : Src Nat}
    (steps : ∀ {j r}, rs[j]? = some r → Label m e (x.st j) r (x.st (j+1)) (qs j) (act j))
    (diff : m.full ≠ m.empty) (full : m.full = base + box.full)
    (scan : box.Scanned base x) (lt : j < rs.length)
    (line : e.code[(x.st j).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] addr)) :
    ∃ k, j = k+1 ∧ act k = .wait true := by
  obtain ⟨k,rfl,_,_,_,_,_,_,_,_,prior,val⟩ := scan.preceding lt line
  have hit := List.getElem?_eq_getElem (Nat.lt_of_succ_lt lt)
  exact ⟨k,rfl,(steps hit).wait (x.step hit) diff prior (by rw [full]; exact val)⟩

end Lachesis.Flow.Barriers.Mailbox.Monitor
