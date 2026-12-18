import Proofs.Kit.Barriers.Dispatch.Monitor

/-! # Inductive content of a checked mailbox graph -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front

variable {m : Monitor} {Q : Type} {c : Crew Q} {role n fuel : Nat} {win : Bool}
  {d : KDecoded} {p : Program} {inp : Inputs} {states : Graph} {q : Cursor}
  {s : State} {v : Site} {g : Guard Nat} {i : Instr Nat}

/-- The finite search has provided a closed graph, with a root for each lane. -/
structure Closed (m : Monitor) (d : KDecoded) (p : Program) (inp : Inputs) (role : Nat)
    (states : Graph) : Prop where
  ready : Watch.Ready m.watch p d.body
  uniform : ∃ C, Warp.prologue d m.entry C
  valid : ∀ z ∈ states, m.valid p inp role states z

private theorem members (h : m.group p role c fuel win) :
    ∃ (inp : Inputs) (states : Graph), (∀ z ∈ states, m.valid p inp role states z) ∧
      ∀ j < c.size role, let l := c.lane role j win
        l.inp.window = inp.window ∧ l.inp.elected = inp.elected ∧ start p l.start ∈ states := by
  simp only [group,Id.run] at h
  split at h
  case h_1 states _ =>
    simp only [pure,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    refine ⟨(c.lane role 0 win).inp,states,fun z hz => h.2 z (Std.HashSet.mem_toList.mpr hz),?_⟩
    intro j hj l
    have mem := h.1 l (List.mem_map_of_mem (List.mem_range.mpr hj))
    exact ⟨mem.1.1,mem.1.2,mem.2⟩
  contradiction

theorem certified {control} (h : m.audit c fuel control d n) (r : role < c.roles) (win : Bool) {j : Nat} (lane : j < c.size role) :
    ∃ p inp states, Closed m d p inp role states ∧
      let l := c.lane role j win
      l.inp.window = inp.window ∧ l.inp.elected = inp.elected ∧ start p l.start ∈ states := by
  simp only [audit,Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨uni,p,hp,ha⟩ := h
  have all := List.all_eq_true.mp ha role (List.mem_range.mpr r)
  simp only [Option.any_eq_true,Bool.and_eq_true] at all
  obtain ⟨x,hx,ok,each⟩ := all
  obtain ⟨inp,S,test,hs⟩ := members (List.all_eq_true.mp each win (by cases win <;> simp))
  refine ⟨x,inp,S,⟨Watch.preparation ?_ ok,⟨_,uni⟩,test⟩,hs j lane⟩
  simp only [focus,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hx
  obtain ⟨_,_,rfl⟩ := hx
  exact Watch.code_of (p := p) hp

/-- The bank last saved at a live-set boundary still describes all the
constants needed at the next selected instruction. -/
def Reached (p : Program) (states : Graph) (s : State) (q : Cursor) :=
  ∃ b prior, Holds (fun _ => 0) b prior ∧
    (∀ d ∈ (p.sites[Watch.next p s.pc]?.getD {}).live, s.regs d = prior.regs d) ∧
    (q,Watch.trim p s.pc b) ∈ states

theorem at_head {b : Bank} (hb : Holds (fun _ => 0) b s)
    (start : (q,Watch.trim p s.pc b) ∈ states) : Reached p states s q := ⟨b,s,hb,fun _ _ => rfl,start⟩

theorem Closed.here (check : Closed m d p inp role states) (h : Reached p states s q)
    (hi : d.body[s.pc]? = some (g,i)) (hs : p.sites[s.pc]? = some v) (ha : v.active) :
    ∃ head : Head, ∃ a, head.pc = s.pc ∧ Holds (fun _ => 0) head.resume s ∧
      (∀ q', (q',head) ∈ states → Reached p states s q') ∧
      m.inspect p inp role head q g i = some a ∧
      ∀ y ∈ m.options p inp head q g i a, y ∈ states := by
  obtain ⟨b,x,hb,base,known⟩ := h
  have here : Watch.next p s.pc = s.pc := by
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check.ready.ok).2 _
      (List.mem_range.mpr (show s.pc < p.code.size by simpa [check.ready.codeEq] using lt))
    simpa [Watch.next,Program.localCheck,check.ready.codeEq,hi,hs,ha] using pass
  have hv := check.valid _ known
  have pc : (Watch.trim p s.pc b).pc = s.pc := here
  simp only [Monitor.valid,check.ready.codeEq,List.getElem?_toArray,pc,hi,Option.any_eq_true,List.all_eq_true] at hv
  obtain ⟨a,ok,more⟩ := hv
  exact ⟨_,a,pc,checkpoint_holds hb base,fun _ mem => ⟨b,x,hb,base,mem⟩,ok,more⟩

end Lachesis.Flow.Barriers.Mailbox.Monitor
