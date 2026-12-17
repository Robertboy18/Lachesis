import Proofs.Exist.PollAction
import Proofs.Kit.Step
import Proofs.Exist.Meetings

/-!
# Returning and stalled polls

Only the last value is loaded into registers. A parity wait runs the
same exit computations regardless of which object answered it. The
other premises of each step come from an arbitrary valid choice.
-/

namespace Lachesis.Exist

namespace Poll

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {M N : Mem L} {t : Th}
  {env : Env R L} {s z : TState R} {r : StepOut L} {g : Guard R} {i : Instr R}

omit [DecidableEq L] in
private theorem clocks {body} (h : runBody env s body = some z) :
    z.meets = s.meets ∧ z.clu = s.clu := by
  induction body generalizing s with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons x body ih =>
    obtain ⟨o,d,xs⟩ := x
    simp only [runBody,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    have hc := ih h
    exact hc

omit [DecidableEq L] in
private theorem polled {fp} {x y : Op Empty .thread}
    (line : env.code[s.pc]? = some (g,i)) (guard : g.eval env s = some true)
    (hf : s.fault = false) (bytes : ∀ l ∈ fp, Byte P l)
    (q : Lachesis.Choice i)
    (h : Instr.step env s i q = some (⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩,z))
    (hm : z.meets = s.meets) (hc : z.clu = s.clu) :
    Polled P env s ⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩ z := by
  refine ⟨?_,hm,hc,rfl,?_⟩
  · unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,guard,h]⟩
  · intro e he
    simp only [List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact ⟨_,rfl,bytes⟩

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

private theorem wait {o sc d' a ph u body p pos hint} {q}
    (geo : Fit P)
    (line : (P.env t).code[s.pc]? = some (g,.waitLoop o sc d' a ph u body p pos hint))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollBytes P.space (P.env t) (.sp .shared) 8)
    (h : Instr.step (P.env t) s (.waitLoop o sc d' a ph u body p pos hint) q = some (r,z)) :
    Action P (P.env t) s M N := by
  obtain ⟨v,w⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨a',ha,fp,hb,_,hh,z',hz,_,he,x,hx,rfl,rfl⟩ := h
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,ok _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len
  have hm := clocks hz
  refine reads (a := .strong .relaxed sc) (b := .strong o sc) (use := .test (.parity (ph.odd x)))
    (e := .parity (ph.odd x)) ne bytes (.inr ⟨_,t,a',rfl,hb⟩) (fun _ => rfl) ?_
  intro v w
  refine ⟨z'.adv,polled line guard hf bytes (v,w) ?_ hm.1 hm.2⟩
  have hy := (Option.guard_eq_some' ()).mpr he
  simp only [Instr.step,ha,hb,hh,hz,hx,hy,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem spin {sem w k d' a cmp sg u p pos} {q}
    (geo : Fit P) (run : ∃ rs, Run (P.env t) (P.env t).start rs s)
    (line : (P.env t).code[s.pc]? = some (g,.spin sem w k d' a cmp sg u p pos))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollLine P.space (P.env t) (.spin sem w k d' a cmp sg u p pos))
    (h : Instr.step (P.env t) s (.spin sem w k d' a cmp sg u p pos) q = some (r,z)) :
    Action P (P.env t) s M N := by
  have fresh := geo.polling t s g _ ⟨run,line,guard⟩ trivial q _ _ h
  obtain ⟨_,_,_⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,n,hn,_,_,rfl,rfl⟩ := h
  obtain ⟨len,data⟩ := geo.bytes hb
  obtain ⟨hw,hk⟩ := ok
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len; omega
  refine reads (a := sem) (b := sem) (use := .ret) (e := .cmp cmp (8*k) sg n pos)
    ne bytes (.inl ⟨cmp,sg,n,pos,by rw [len],fresh _ List.mem_cons_self⟩) (fun _ => rfl) ?_
  intro v u
  obtain ⟨x,hx⟩ := Loaded.exists k u
  let z' := ((s.set d' x).set p (AluOp.apply (.setp cmp (8*k) sg) [x,n])).adv
  refine ⟨z',polled line guard hf bytes (v,u,x) ?_ rfl rfl⟩
  have hguard := (Option.guard_eq_some' ()).mpr hx
  simp only [Instr.step,ha,hb,hn,hguard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,z']

private theorem atomic {sem w k d' a xs cmp sg u p pos} {q}
    (geo : Fit P) (run : ∃ rs, Run (P.env t) (P.env t).start rs s)
    (line : (P.env t).code[s.pc]? = some (g,.casSpin sem w k d' a xs cmp sg u p pos))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollLine P.space (P.env t) (.casSpin sem w k d' a xs cmp sg u p pos))
    (h : Instr.step (P.env t) s (.casSpin sem w k d' a xs cmp sg u p pos) q = some (r,z)) :
    Action P (P.env t) s M N := by
  have fresh := geo.polling t s g _ ⟨run,line,guard⟩ trivial q _ _ h
  have proper := (geo.nodup t s r z (by
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,guard,h]⟩)).1
  obtain ⟨_,_,_⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,ys,hs,⟨b,x⟩,he,n,hn,_,_,rfl,rfl⟩ := h
  have pair : ys.map (· % 2 ^ (8 * k)) = [b,x] := by
    split at he
    · cases he; assumption
    · cases he
  obtain ⟨hw,hk,stable⟩ := ok
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have nd : fp.Nodup := proper _ List.mem_cons_self rfl
  have inside := geo.aligned t _ _ _ _ _ _ _ _ _ _ _ _ (List.mem_of_getElem? line) _ _ hb
  refine cas (sem := sem) nd len bytes (fresh _ List.mem_cons_self) inside hk (stable _ _ _ _ _ hs pair hn) ?_
  intro v u
  obtain ⟨m,hm⟩ := Loaded.exists k u
  let z' := ((s.set d' m).set p (AluOp.apply (.setp cmp (8*k) sg) [m,n])).adv
  refine ⟨z',polled line guard hf bytes (v,u,m) ?_ rfl rfl⟩
  have hguard := (Option.guard_eq_some' ()).mpr hm
  simp only [Instr.step,ha,hb,hs,pair,hn,hguard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,z']

theorem act (geo : Fit P) (run : ∃ rs, Run (P.env t) (P.env t).start rs s)
    (active : PollAt (P.env t) s) : Action P (P.env t) s M N := by
  obtain ⟨g,i,line,guard,mask,dep,r,z,h⟩ := active
  have ok := geo.polls t g i (List.mem_of_getElem? line)
  unfold Valid at h
  rw [line] at h
  obtain ⟨q,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',guard,
    Option.some.injEq] at h
  obtain ⟨_,hf,_,rfl,h⟩ := h
  unfold independent at dep
  rw [mask] at dep
  split at dep
  · exact wait geo line guard hf ok h
  · exact spin geo run line guard hf ok h
  · exact atomic geo run line guard hf ok h
  · cases dep

end Poll

/-! ## Scheduling a batch of polls

Try active threads in order. A returning poll runs at the initial cut,
dropping tentative attempts. Otherwise each thread takes its first
stage, and all blocked stages are checked at the same final memory. -/

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

private theorem schedule {M N : Mem L}  (keep : Poll.Keeps P M N)
    (a : Cut P) (xs : List Th) (nd : xs.Nodup)
    (act : ∀ t ∈ xs, ∀ O : Mem L,
      Poll.Action P (P.env t) (a.s t) M O) :
    (∃ t ∈ xs, ∃ r z, Polled P (P.env t) (a.s t) r z ∧ Serial P.space M r) ∨
    ∃ (r : Th → StepOut L) (z : Th → TState R),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let F := es.foldl Effect.advance N
      Scan P.space N es ∧ Poll.Keeps P M F ∧
      ∀ t ∈ xs, Polled P (P.env t) (a.s t) (r t) (z t) ∧
        ∀ Z, Poll.Published P F Z → Stalled P.space Z (r t) 1 := by
  induction xs generalizing N with
  | nil => exact .inr ⟨fun _ => ⟨[],[]⟩,a.s,trivial,keep,by simp⟩
  | cons t ts ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp act
    rcases head N with yes | ⟨b,u,hb,scan,pres,stuck⟩
    · exact .inl ⟨t,.head _,yes⟩
    rcases ih (keep.trans pres) nd tail with ⟨v,hv,h⟩ | ⟨r,z,sc,fk,rest⟩
    · exact .inl ⟨v,List.mem_cons_of_mem _ hv,h⟩
    let recAt (i) := if i = t then b else r i
    let Z (i) := if i = t then u else z i
    have ne (i) (hi : i ∈ ts) : i ≠ t := by rintro rfl; exact ht hi
    have he : ts.flatMap (fun i => beforeStage (recAt i) 1) =
        ts.flatMap (fun i => beforeStage (r i) 1) :=
      List.flatMap_congr fun i hi => by simp [recAt,ne i hi]
    right
    refine ⟨recAt,Z,?_⟩
    rw [List.flatMap_cons,he,show recAt t = b from ite_eq_left rfl]
    simp only [List.foldl_append]
    refine ⟨scan.append sc,fk,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with ei | hi
    · subst i
      rw [show recAt t = b from ite_eq_left rfl,show Z t = u from ite_eq_left rfl]
      exact ⟨hb,stuck _ fk⟩
    · rw [show recAt i = r i from ite_eq_right (ne i hi),show Z i = z i from ite_eq_right (ne i hi)]
      exact rest _ hi

theorem poll_batch (geo : Fit P)
    {M : Mem L}  (a : Cut P) (xs : List Th) (nd : xs.Nodup)
    (active : ∀ t ∈ xs, PollAt (P.env t) (a.s t)) :
    (∃ t ∈ xs, ∃ r z, Polled P (P.env t) (a.s t) r z ∧ Serial P.space M r) ∨
    ∃ (r : Th → StepOut L) (z : Th → TState R),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let N := es.foldl Effect.advance M
      Scan P.space M es ∧ (∀ l, ¬Byte P l → N l = M l) ∧
      ∀ t ∈ xs, Polled P (P.env t) (a.s t) (r t) (z t) ∧
        ∀ Z, Poll.Published P N Z → Stalled P.space Z (r t) 1 := by
  have choices (t) (ht : t ∈ xs) (N : Mem L)  :
      Poll.Action P (P.env t) (a.s t) M N := by
    exact Poll.act (t := t) geo ⟨_,a.run t⟩ (active _ ht)
  rcases schedule Poll.Keeps.refl a xs nd choices with h | ⟨r,z,scan,keep,all⟩
  · exact .inl h
  · exact .inr ⟨r,z,scan,keep.other,all⟩

end Lachesis.Exist
