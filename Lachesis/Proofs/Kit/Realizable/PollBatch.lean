import Proofs.Kit.Realizable.PollAction
import Proofs.Kit.Step
import Proofs.Kit.Realizable.Front.PollCode

/-!
# Returning and stalled polls

Only the last value is loaded into registers. A parity wait runs the
same exit computations regardless of which object answered it. The
other premises of each step come from an arbitrary valid choice.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

namespace Poll

variable {ℓ : KLaunch} {d : KDecoded} {M N : Mem} {c t : Nat}
  {env : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}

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

private theorem polled {fp} {x y : Op Empty .thread}
    (line : env.code[s.pc]? = some (g,i)) (guard : g.eval env s = some true)
    (hf : s.fault = false) (bytes : ∀ l ∈ fp, Byte l)
    (q : Lachesis.Choice i)
    (h : Instr.step env s i q = some (⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩,z))
    (hm : z.meets = s.meets) (hc : z.clu = s.clu) :
    Polled env s ⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩ z := by
  refine ⟨?_,hm,hc,rfl,?_⟩
  · unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,guard,h]⟩
  · intro e he
    simp only [List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact ⟨_,rfl,bytes⟩

private theorem wait {o sc d' a ph u body p pos hint} {q}
    (geo : Layout.Facts ℓ d) (base : M.Ok) (now : N.Ok)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,.waitLoop o sc d' a ph u body p pos hint))
    (guard : g.eval (ℓ.env d c t) s = some true) (hf : s.fault = false)
    (h : Instr.step (ℓ.env d c t) s (.waitLoop o sc d' a ph u body p pos hint) q = some (r,z)) :
    Action ℓ d (ℓ.env d c t) s M N := by
  obtain ⟨v,w⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨a',ha,fp,hb,_,hh,z',hz,_,he,x,hx,_⟩ := h
  obtain ⟨_,len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte l := (data l hl).byte (by decide)
  have ne : fp ≠ [] := by intro h; simp [h] at len
  have hm := clocks hz
  refine reads (a := .strong .relaxed sc) (b := .strong o sc) (use := .test (.parity (ph.odd x)))
    (e := .parity (ph.odd x)) base now ne bytes (.inr ⟨_,c,t,a',rfl,hb⟩) (fun _ => rfl) ?_
  intro v w
  refine ⟨z'.adv,polled line guard hf bytes (v,w) ?_ hm.1 hm.2⟩
  have hy := (Option.guard_eq_some' ()).mpr he
  simp only [Instr.step,ha,hb,hh,hz,hx,hy,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem spin {sem w k d' a cmp sg u p pos} {q}
    (geo : Layout.Facts ℓ d) (base : M.Ok) (now : N.Ok)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,.spin sem w k d' a cmp sg u p pos))
    (guard : g.eval (ℓ.env d c t) s = some true) (hf : s.fault = false)
    (ok : Reader.Checked (.spin sem w k d' a cmp sg u p pos))
    (h : Instr.step (ℓ.env d c t) s (.spin sem w k d' a cmp sg u p pos) q = some (r,z)) :
    Action ℓ d (ℓ.env d c t) s M N := by
  obtain ⟨_,_,_⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨y,ha,fp,hb,n,hn,_⟩ := h
  obtain ⟨_,len,data⟩ := geo.bytes hb
  obtain ⟨hw,hk⟩ := ok
  have bytes (l) (hl : l ∈ fp) : Byte l := (data l hl).byte hw
  have ne : fp ≠ [] := by intro h; simp [h] at len; omega
  refine reads (a := sem) (b := sem) (use := .ret) (e := .cmp cmp (8*k) sg n pos)
    base now ne bytes (.inl ⟨cmp,sg,n,pos,by rw [len]⟩) (fun _ => rfl) ?_
  intro v u
  obtain ⟨x,hx⟩ := Loaded.exists k u
  let z' := ((s.set d' x).set p (AluOp.apply (.setp cmp (8*k) sg) [x,n])).adv
  refine ⟨z',polled line guard hf bytes (v,u,x) ?_ rfl rfl⟩
  have hguard := (Option.guard_eq_some' ()).mpr hx
  simp only [Instr.step,ha,hb,hn,hguard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,z']

private theorem atomic {sem w k d' a xs cmp sg u p pos} {q}
    (geo : Layout.Facts ℓ d) (base : M.Ok) (now : N.Ok)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,.casSpin sem w k d' a xs cmp sg u p pos))
    (guard : g.eval (ℓ.env d c t) s = some true) (hf : s.fault = false)
    (ok : Reader.Checked (.casSpin sem w k d' a xs cmp sg u p pos))
    (h : Instr.step (ℓ.env d c t) s (.casSpin sem w k d' a xs cmp sg u p pos) q = some (r,z)) :
    Action ℓ d (ℓ.env d c t) s M N := by
  obtain ⟨_,_,_⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨y,ha,fp,hb,ys,hs,⟨b,x⟩,he,n,hn,_⟩ := h
  have pair : ys.map (· % 2 ^ (8 * k)) = [b,x] := by
    split at he
    · cases he; assumption
    · cases he
  obtain ⟨hw,hk,stable⟩ := ok
  have bytes (l) (hl : l ∈ fp) : Byte l := ((geo.bytes hb).2.2 l hl).byte hw
  refine cas (sem := sem) base now geo hb hw hk (stable _ _ _ _ _ _ hs pair hn) ?_
  intro v u
  obtain ⟨m,hm⟩ := Loaded.exists k u
  let z' := ((s.set d' m).set p (AluOp.apply (.setp cmp (8*k) sg) [m,n])).adv
  refine ⟨z',polled line guard hf bytes (v,u,m) ?_ rfl rfl⟩
  have hguard := (Option.guard_eq_some' ()).mpr hm
  simp only [Instr.step,ha,hb,hs,pair,hn,hguard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,z']

theorem act (geo : Layout.Facts ℓ d) (base : M.Ok) (now : N.Ok)
    (checked : ∀ g i, (ℓ.env d c t).code[s.pc]? = some (g,i) → Reader.Checked i)
    (active : PollAt (ℓ.env d c t) s) : Action ℓ d (ℓ.env d c t) s M N := by
  obtain ⟨g,i,line,guard,mask,dep,r,z,h⟩ := active
  have ok := checked g i line
  unfold Valid at h
  rw [line] at h
  obtain ⟨q,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',guard,
    Option.some.injEq] at h
  obtain ⟨_,hf,_,rfl,h⟩ := h
  unfold independent at dep
  rw [mask] at dep
  split at dep
  · exact wait geo base now line guard hf h
  · exact spin geo base now line guard hf ok h
  · exact atomic geo base now line guard hf ok h
  · cases dep

end Poll

/-! ## Scheduling a batch of polls

Try active threads in order. A returning poll runs at the initial cut,
dropping tentative attempts. Otherwise each thread takes its first
stage, and all blocked stages are checked at the same final memory. -/

variable {ℓ : KLaunch} {d : KDecoded}

private theorem schedule {M N : Mem} (now : N.Ok) (keep : Poll.Keeps ℓ d M N)
    (a : Cut ℓ d) (xs : List (Th ℓ)) (nd : xs.Nodup)
    (act : ∀ t ∈ xs, ∀ O : Mem, O.Ok →
      Poll.Action ℓ d ((ℓ.prog d).env t) (a.s t) M O) :
    (∃ t ∈ xs, ∃ r z, Polled ((ℓ.prog d).env t) (a.s t) r z ∧ Serial d M r) ∨
    ∃ (r : Th ℓ → StepOut Loc) (z : Th ℓ → TState Reg),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let F := es.foldl Effect.advance N
      Scan d N es ∧ F.Ok ∧ Poll.Keeps ℓ d M F ∧
      ∀ t ∈ xs, Polled ((ℓ.prog d).env t) (a.s t) (r t) (z t) ∧ Stalled d F (r t) 1 := by
  induction xs generalizing N with
  | nil => exact .inr ⟨fun _ => ⟨[],[]⟩,a.s,trivial,now,keep,by simp⟩
  | cons t ts ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp act
    rcases head N now with yes | ⟨b,u,hb,scan,ok,pres,stuck⟩
    · exact .inl ⟨t,.head _,yes⟩
    rcases ih ok (keep.trans pres) nd tail with ⟨v,hv,h⟩ | ⟨r,z,sc,fo,fk,rest⟩
    · exact .inl ⟨v,List.mem_cons_of_mem _ hv,h⟩
    let R (i) := if i = t then b else r i
    let Z (i) := if i = t then u else z i
    have ne (i) (hi : i ∈ ts) : i ≠ t := by rintro rfl; exact ht hi
    have he : ts.flatMap (fun i => beforeStage (R i) 1) =
        ts.flatMap (fun i => beforeStage (r i) 1) :=
      List.flatMap_congr fun i hi => by simp [R,ne i hi]
    right
    refine ⟨R,Z,?_⟩
    rw [List.flatMap_cons,he,show R t = b from ite_eq_left rfl]
    simp only [List.foldl_append]
    refine ⟨scan.append sc,fo,fk,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with ei | hi
    · subst i
      rw [show R t = b from ite_eq_left rfl,show Z t = u from ite_eq_left rfl]
      exact ⟨hb,stuck _ fo fk⟩
    · rw [show R i = r i from ite_eq_right (ne i hi),show Z i = z i from ite_eq_right (ne i hi)]
      exact rest _ hi

theorem poll_batch {text : String} (hd : decodeKernelText text = .ok d) (geo : Layout.Facts ℓ d)
    {M : Mem} (hM : M.Ok) (a : Cut ℓ d) (xs : List (Th ℓ)) (nd : xs.Nodup)
    (active : ∀ t ∈ xs, PollAt ((ℓ.prog d).env t) (a.s t)) :
    (∃ t ∈ xs, ∃ r z, Polled ((ℓ.prog d).env t) (a.s t) r z ∧ Serial d M r) ∨
    ∃ (r : Th ℓ → StepOut Loc) (z : Th ℓ → TState Reg),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let N := es.foldl Effect.advance M
      Scan d M es ∧ N.Ok ∧ (∀ l, ¬Byte l → N l = M l) ∧
      ∀ t ∈ xs, Polled ((ℓ.prog d).env t) (a.s t) (r t) (z t) ∧ Stalled d N (r t) 1 := by
  have choices (t) (ht : t ∈ xs) (N : Mem) (ok : N.Ok) :
      Poll.Action ℓ d ((ℓ.prog d).env t) (a.s t) M N := by
    exact Poll.act (c := t.1.val) (t := t.2.val) geo hM ok
      (fun _ _ h => Reader.decoded_line hd h) (active _ ht)
  rcases schedule hM Poll.Keeps.refl a xs nd choices with h | ⟨r,z,scan,ok,keep,all⟩
  · exact .inl h
  · exact .inr ⟨r,z,scan,ok,keep.other,all⟩

end Lachesis.Realizable
