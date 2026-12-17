import Tests.PairRoom.Layout
import Tests.PairRoom.Paths

/-!
# The cluster barrier and allocator accesses of the four threads

Keep just the arrivals, waits and allocator writes, each at its
position in the record. A grant of the even CTA has two allocator
updates, one at each of stages two and three. A free writes just the
issuing CTA's allocator, even if it waits on the other allocator.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

set_option maxHeartbeats 800000

/-- Only writes count on the allocators. A free can also read its peer. -/
def watch : Ev Loc → Bool
  | .acc a => a.fp.any fun l => match l with
    | .cround .. => true
    | .alloc _ => a.op.writes
    | _ => false
  | _ => false

def watched (r : StepOut Loc) := (positions [r]).filter fun p => watch p.2.2.2

def arrives (n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.cround 0 n],.rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none v⟩

def waits (n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.cround 0 n],.read (.strong .acquire .cluster) (.wait (.reached 4)) v⟩

def grant (c b : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.alloc c],.rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩

def free (c a : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.alloc c],.rmw .weak (.dealloc a 8) none v⟩

def Events (t : Fin 4) (n : Nat) (r : StepOut Loc) : Line → Prop
  | .arrive => ∃ v, watched r = [(0,2,0,arrives n v)]
  | .wait => ∃ v, watched r = [(0,2,0,waits n v)]
  | .alloc _ => if t.val/2 = 0 then ∃ b v u, v.fits b 8 ∧ u.fits b 8 ∧
      watched r = [(0,2,0,grant 0 b v),(0,3,0,grant 1 b u)]
    else watched r = []
  | .free a => ∃ v, watched r = [(0,2,0,free (t.val / 2) a v)]
  | .exit => watched r = []

def CleanRecord (test : Sample) (r : StepOut Loc) : Prop := r.unit = [] ∧ ∀ x ∈ r.own.flatten, Regular test x.fp

private def Record (test : Sample) (t : Fin 4) (s z : TState Reg) (l : Line) (r : StepOut Loc) :=
  CleanRecord test r ∧ (z.fault = false → Events t (s.clu / 2) r l)

private theorem clear {xs : List Loc} (hx : Data test xs) (op : Op Empty .thread) :
    watch (.acc ⟨xs,op⟩) = false := by
  rw [watch,List.any_eq_false]
  intro x h
  have he := hx.2 x h
  cases x <;> first | exact Bool.false_ne_true | exact (he rfl).elim

variable {t : Fin 4} {s z : TState Reg} {l : Line} {r : StepOut Loc}

private theorem rejected {x ins} :
    Record test t s {s with fault := true} l ⟨[[meetEv (test.core.env t) s x ins]],[]⟩ := by
  simp [Record,CleanRecord,meetEv,Ev.fp,single]

private theorem size (test : Sample) : ∀ u : Fin 4, (test.core.env u).cluSize = 4 := by cases test <;> native_decide

private theorem peer_of_first : peerCta K 0 = some 1 := by decide

private theorem request_step {a} (ck : Checked test t (.alloc a))
    {c : Choice (.alloc (.shared a) (.imm 256) : Instr Reg)}
    (h : Instr.step (test.core.env t) s (.alloc (.shared a) (.imm 256)) c = some (r,z)) :
    Record test t s z (.alloc a) r := by
  obtain ⟨mt,v,b,u,w,w',pv,blk⟩ := c
  have ⟨_,hm,_,ha,hp⟩ := layout test t
  have rank := rank_all test t
  simp only [Instr.step,TState.val,show nUnits 256 = some 8 by decide,ha,hp,rank,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
  obtain ⟨dst,hby,ss,hss,h⟩ := h
  have data := ck _ rfl dst hby
  obtain ⟨rs,hrs,h⟩ := tcStep_cases h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact rejected
  rcases (show t.val / 2 = 0 ∨ t.val / 2 = 1 by omega) with even | odd
  · rw [even] at hp rank
    simp only [Env.sides,hp,rank,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      List.map_cons,List.map_nil,Nat.zero_mod,beq_self_eq_true,↓reduceIte] at hss
    subst hss
    simp only [even,leads_all,↓reduceIte,Option.isSome_some,Option.any_some,Bool.true_and,Nat.zero_mod,
      Nat.reduceBEq,Bool.false_eq_true,List.length_cons,List.length_nil,Nat.reduceAdd,
      List.take_succ_cons,List.take_zero,Option.bind_eq_some_iff] at hrs
    obtain ⟨_,hg,ls,hls,cs,hcs,hrs⟩ := hrs
    simp [List.mapM_cons,pairOf,peer_of_first] at hls
    subst hls
    have fits : v.fits b 8 ∧ pv.fits b 8 := by
      simp only [guard] at hg
      split at hg
      · rename_i hf; simpa using hf
      · cases hg
    have cells : Data test cs.flatten := by
      simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,mapM_some_self] at hcs
      obtain ⟨xs,⟨ls,hl,rfl⟩,_,⟨ys,⟨bs,hb,hy⟩,_,rfl,rfl⟩,rfl⟩ := hcs
      obtain rfl := Option.some.inj (hl.symm.trans hb)
      simpa using paired_span even hl hy
    simp only [Option.pure_def,Option.some.injEq] at hrs
    subst rs
    constructor
    · cases blk <;> simp [CleanRecord,syncEvs,meetEv,Ev.fp,single,cells.1,data.1]
    · intro _
      rw [Events,ite_eq_left even]
      refine ⟨b,v,pv,fits.1,fits.2,?_⟩
      cases blk <;> simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,grant,
        List.filter_cons,clear cells,clear data,pairOf] <;> simp [watch,Op.writes]
  · simp only [odd,leads_all,↓reduceIte,Option.isSome_some,Option.any_some,Bool.true_and,Nat.reduceMod,
      Nat.reduceBEq,Option.pure_def,Option.some.injEq] at hrs
    subst rs
    constructor
    · simp [CleanRecord,syncEvs,meetEv,Ev.fp,single,data.1]
    · intro _
      rw [Events,ite_eq_right (by omega)]
      simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,
        List.filter_cons,clear data,pairOf]; simp [watch,Op.writes]

private theorem release {a} {c : Choice (.dealloc (.imm a) (.imm 256) : Instr Reg)}
    (h : Instr.step (test.core.env t) s (.dealloc (.imm a) (.imm 256)) c = some (r,z)) :
    Record test t s z (.free a) r := by
  obtain ⟨mt,v,u,w,blk⟩ := c
  have ⟨_,hm,_,ha,hp⟩ := layout test t
  simp only [Instr.step,TState.val,show nUnits 256 = some 8 by decide,ha,
    Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨rs,hrs,h⟩ := tcStep_cases h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact rejected
  simp only [leads_all,↓reduceIte,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hrs
  obtain ⟨cs,hcs,rfl⟩ := hrs
  have cells := unpaired_span hcs
  obtain ⟨_,pe,_⟩ := peer t
  constructor
  · cases blk <;> simp [CleanRecord,syncEvs,meetEv,Ev.fp,single,cells.1,Env.peerWait,hp,pairOf,pe]
  · intro _
    refine ⟨v,?_⟩
    cases blk <;> simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,free,
      List.filter_cons,clear cells,Env.peerWait,hp,pairOf,pe] <;> simp [watch,Op.writes]

private theorem record (ck : Checked test t l) {c : Choice l.instr}
    (h : Instr.step (test.core.env t) s l.instr c = some (r,z)) : Record test t s z l r := by
  cases l with
  | alloc => exact request_step ck h
  | free => exact release h
  | exit =>
    cases c; cases Option.some.inj h
    simp [Record,CleanRecord,Events,Ev.fp,empty,watched,positions,posFrom,List.zipIdx_cons,watch]
  | arrive | wait =>
    obtain ⟨mt,v⟩ := c
    simp only [Line.instr,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    rcases meetStep_cases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · constructor
      · simp [CleanRecord,syncEvs,meetEv,Ev.fp,single]
      · intro _
        refine ⟨v,?_⟩
        simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,(layout test t).2.1,
          (layout test t).2.2.1,arrives,waits,size,watch,Op.writes]
    · exact rejected

theorem clean_record (hv : Valid (test.core.env t) s r z) : CleanRecord test r := by
  have clear := hv.fault
  unfold Valid at hv
  split at hv
  · rename_i _ _ line
    obtain ⟨l,eq,ck⟩ := checked (List.mem_of_getElem? line)
    cases eq
    obtain ⟨c,h⟩ := hv
    rw [step_unguarded clear] at h
    exact (record ck h).1
  · exact hv.elim

theorem events {runs : Fin 4 → List (StepOut Loc)} (hr : test.core.Runs runs) {i}
    (at_ : (runs t)[i]? = some r) (line : (test.script t)[i]? = some l) :
    Events t ((before test t i).clu / 2) r l := by
  obtain ⟨s,hs⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run hs
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have code := code_at test t line
  rw [← (prefix_pc hr x lt).2] at code
  have hv := x.step at_
  have hf := accepted hr at_ hv code
  have clear := hv.fault
  have ck : Checked test t l := by
    obtain ⟨l',eq,ck⟩ := checked (List.mem_of_getElem? code)
    cases l <;> cases l' <;> simp [Line.instr] at eq <;> first | exact ck | subst_vars; exact ck
  unfold Valid at hv
  rw [code] at hv
  obtain ⟨c,h⟩ := hv
  rw [step_unguarded clear] at h
  rw [← (path hr x lt.le).2]
  exact (record ck h).2 hf

end Lachesis.PairRoom.Sample
