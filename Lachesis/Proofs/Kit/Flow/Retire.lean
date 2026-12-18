import Proofs.Kit.Flow.Return

/-!
# The end of an issued path

After the last operation with no outputs, the same bank describes a fall-through
even if the operation failed. A walk with resolved guards and only an exit left
then excludes any subsequent memory or meeting event, including under D-UB.
-/

namespace Lachesis.Flow

open Prog

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {s : State} {cfg : Config}
  {p : Path} {b : Bank} {pc stop fuel cursor : Nat} {rs : List (StepOut L)}

theorem _root_.Lachesis.Prog.Later.exited {R L : Type} [DecidableEq R] {e : Env R L}
    {s : TState R} {rs : List (StepOut L)} (h : Later e s rs) (he : Exited e s) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_,_,hv | ⟨no,-⟩,-⟩ := h
    · unfold Valid at hv
      rw [he] at hv
      contradiction
    · exact (no.1 he).elim

theorem dealloc_port {i : Instr Nat} {args data ds}
    (h : port i = some ⟨.dealloc,args,data,ds⟩) : ds = [] ∧ ∃ a n, i = .dealloc a n := by
  fun_cases port i <;> simp only [port] at h
  all_goals try split at h
  all_goals cases h
  exact ⟨rfl,_,_,rfl⟩

private theorem exit_of_port {i : Instr Nat} {args data ds}
    (h : port i = some ⟨.exit,args,data,ds⟩) : i = .exit := by
  fun_cases port i <;> simp only [port] at h
  all_goals try split at h
  all_goals first | rfl | contradiction | cases h

theorem exit_only (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce)
    (hd : ∀ k, cfg.choose k = none) (hb : Holds ρ b s) (hf : s.fault = false)
    (h : walk cfg e.code.toArray stop fuel s.pc b cursor = some p) (he : p.next = e.code.length)
    (hq : ∀ k c, (k,some c) ∈ p.log → c.tag = .exit)
    (hl : Later e s rs) : ∀ r ∈ rs, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩ := by
  induction fuel generalizing s b p cursor rs with
  | zero => contradiction
  | succ k ih =>
    rcases rs with _|⟨r,rs⟩
    · simp
    obtain ⟨z,u,hv,ht⟩ := hl
    have step : (∃ r' u', Valid e s r' u') → Valid e s r u :=
      fun ⟨r',u',h⟩ => hv.resolve_right (fun h' => h'.1.2 _ _ h)
    obtain ⟨k',⟨g,i⟩,m,hk,hcode,hm,hh⟩ := walk_cases h
    cases Nat.succ.inj hk
    simp only [List.getElem?_toArray] at hcode
    simp only [List.size_toArray] at hm
    have dir : Directed e s cfg := fun a ha => by rw [hd] at ha; contradiction
    rcases move_ok hw hs hb hf hcode dir hm with
      ⟨_,can,after⟩ | ⟨c,ds,vs,hc,⟨g',code,on⟩,⟨args,data,port',_⟩,_⟩
    · obtain ⟨rfl,hpc,ok,bank⟩ := after r u (step can)
      refine List.forall_mem_cons.mpr ⟨.inl rfl,?_⟩
      rcases hh with ⟨_,_,q,hq',rfl⟩ | ⟨_,rfl⟩
      · rw [← hpc] at hq'
        exact ih bank ok hq' he (fun _ _ hm => hq _ _ (.tail _ hm)) ⟨z,ht⟩
      · have endpc : u.pc = e.code.length := hpc.trans he
        have nil := Later.exited (e := e) (s := u) (rs := rs) ⟨z,ht⟩ (by simp [Exited,endpc])
        simp [nil]
    · have head : (s.pc,some c) ∈ p.log := by
        rw [← hc]
        rcases hh with ⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact .head _
      rw [hq _ _ head] at port'
      cases exit_of_port port'
      obtain ⟨ch,eq⟩ := took code on hf (step (Can.valid code on hf ⟨(),_,_,rfl⟩))
      cases ch
      cases eq
      have nil := Later.exited (e := e) (rs := rs) ⟨z,ht⟩ (by simp [Exited])
      simp [nil]

/-- At any live call with no destination registers, replay the checked silent
suffix from the same registers and the successor PC. No step of the call itself
is required. -/
theorem Tape.retire {x : Tape e rs} {i j base : Nat} {c : Call}
    (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce) (hd : ∀ k, cfg.choose k = none)
    (hb : x.Live i → x.First base i ∧ (x.st i).pc = pc ∧ Holds ρ b (x.st i))
    (h : walk cfg e.code.toArray stop fuel pc b cursor = some p)
    (hr : x.Replies base cfg ρ p.log) (he : p.next = e.code.length)
    (hit : p.log[j]? = some ((x.st (i+j)).pc,some c)) (live : x.Live (i+j))
    (out : ∀ z ds, Fired e (x.st (i+j)) z → AtCall e (x.st (i+j)) z ρ c ds → ds = [])
    (next : c.tag ≠ .exit)
    (last : ∀ q a, (q,some a) ∈ p.log → (x.st (i+j)).pc < q → a.tag = .exit)
    {u : State} (hp : u.pc = (x.st (i+j)).pc + 1) (hf : u.fault = false)
    (hu : u.regs = (x.st (i+j)).regs) {tail} (hl : Later e u tail) :
    ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩ := by
  induction fuel generalizing pc b i j p cursor with
  | zero => contradiction
  | succ k ih =>
    have hi := live.earlier (Nat.le_add_right i j)
    obtain ⟨hfirst,rfl,hbank⟩ := hb hi
    obtain ⟨k',⟨g,z⟩,m,hk,hcode,hm,hh⟩ := walk_cases h
    cases Nat.succ.inj hk
    simp only [List.getElem?_toArray] at hcode
    simp only [List.size_toArray] at hm
    have dir : Directed e (x.st i) cfg := fun a ha => by rw [hd] at ha; contradiction
    have step := move_ok hw hs hbank hi.2 hcode dir hm
    cases j with
    | zero =>
      have hc : m.call = some c := by
        rcases hh with ⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact (Prod.mk.inj (Option.some.inj hit)).2
      rcases step with ⟨eq,_⟩ | ⟨a,ds,vs,ha,hfire,hargs,_,hm',hbank'⟩
      · cases eq.symm.trans hc
      cases Option.some.inj (ha.symm.trans hc)
      cases out z ds hfire hargs
      have hpc : u.pc = m.next := by
        rw [hm',hp]
        cases ht : c.tag <;> first | rfl | contradiction
      have hu' : Holds ρ m.bank u := by rw [hbank']; exact hbank.change hu
      rcases hh with ⟨hlt,_,q,hq,rfl⟩ | ⟨_,rfl⟩
      · rw [← hpc] at hq hlt
        refine exit_only hw hs hd hu' hf hq he ?_ hl
        intro a y hy
        exact last a y (.tail _ hy) (lt_of_lt_of_le hlt ((walk_order hq).2.1 _ hy).1)
      · have endpc : u.pc = e.code.length := hpc.trans he
        simp [hl.exited (by simp [Exited,endpc])]
    | succ j =>
      rcases hh with ⟨hlt,_,q,hq,rfl⟩ | ⟨_,rfl⟩
      swap
      · simp at hit
      rw [show i+(j+1) = i+1+j by omega] at hit live out last hp hu
      have hi' := live.earlier (Nat.le_add_right (i+1) j)
      have cont : (x.st (i+1)).pc = m.next ∧ Holds ρ m.bank (x.st (i+1)) := by
        rcases step with ⟨_,_,after⟩ | ⟨a,ds,vs,ha,hfire,hargs,hrep,hm',hbank'⟩
        · obtain ⟨_,hpc,_,hb'⟩ := after _ _ (x.step (List.getElem?_eq_getElem hi'.1))
          exact ⟨hpc,hb'⟩
        · obtain ⟨hpc,hres⟩ := hr (by rw [← ha]; exact .head _) hfirst hfire hargs hrep hi'
          exact ⟨hpc.trans hm'.symm,hbank' ▸ hres _ hbank⟩
      exact ih (fun _ => ⟨hfirst.next (hlt.trans_eq cont.1.symm),cont⟩) hq
        (fun _ _ _ _ _ _ mem => hr (.tail _ mem)) he hit live out
        (fun a y hy => last a y (.tail _ hy)) hp hu

end Lachesis.Flow
