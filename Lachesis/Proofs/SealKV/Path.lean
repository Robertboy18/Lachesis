import Proofs.Kit.Flow.Segment
import Proofs.Kit.Flow.Tape

/-!
The merge's noncoherent loads use the same address and register port as a
weak global load. The symbolic walk uses that port. Its proof discharges
each effect against the original instruction, including all four element
reads of a vector load.
-/

namespace Lachesis.SealKV

open Flow

private def portInstr : Instr Nat → Instr Nat
  | .ldNc k ds a => .ld .weak (.sp .global) k ds a
  | i => i

private def portLine (l : Line) : Line := (l.1, portInstr l.2)

/-- The transfer plan of one straight path. -/
inductive Access
  | ordinary (t : Transfer)
  | input (a : Term) (values : List Value)

def Access.reply : Access → Call → Option (List Value)
  | .ordinary t, c => t.reply c
  | .input a vs, c =>
    if c = ⟨.load (.sp .global) 4 vs.length, [a]⟩ then some vs else none

/-- A record emitted by a noncoherent vector load. -/
def ncRecord (fps : List (List L)) (cs : List (Val × Nat)) : StepOut L :=
  ⟨[(fps.zip cs).map fun (fp, v, _) => .acc ⟨fp, .nc v⟩], []⟩

def Access.Ok (e : Env Nat L) (ρ : Valuation) (P Q : StepOut L → Prop) : Access → Prop
  | .ordinary t =>
    (match t with | .load w .. => w = .sp .param | .store .. => True) ∧ t.Ok e ρ P Q
  | .input a vs => ∃ fps, e.elems (.sp .global) 4 vs.length (a.eval ρ) = some fps ∧
      ∀ cs, cs.length = vs.length → (∀ c ∈ cs, Loaded 4 c.1 c.2) →
        P (ncRecord fps cs) → Q (ncRecord fps cs) ∧ List.Forall₂ (Fits ρ) vs (cs.map Prod.snd)

private theorem input_effect {L : Type} {e : Env Nat L} {s : State}
    {ρ : Valuation} {P Q : StepOut L → Prop} {a : Src Nat} {addr : Term}
    {ds : List Nat} {vs : List Value}
    (ht : (Access.input addr vs).Ok e ρ P Q)
    (hc : e.code[s.pc]? = some (none, .ldNc 4 ds a))
    (hf : s.fault = false) (hval : s.val e a = some (addr.eval ρ)) (hlen : ds.length = vs.length) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = s.pc+1 ∧ z.fault = false ∧ Results ρ s z ds vs := by
  obtain ⟨fps, hfp, hword⟩ := ht
  have helems : e.elems (.sp .global) 4 ds.length (s.num e a) = some fps := by
    rw [TState.num_of_val hval, hlen]
    exact hfp
  constructor
  · exact progress_ldNc hc hf hval (by simp [hlen, hfp])
  · intro r z hv hp
    obtain ⟨fps', cs, hfp', hcs, hloaded, rfl, rfl⟩ := valid_ldNc hc hv
    rw [helems] at hfp'
    cases hfp'
    obtain ⟨hq, hwords⟩ := hword cs (hcs.trans hlen) hloaded hp
    have hframe : ∀ (zs : List (Nat × Val × Nat)) (u : State),
        let z := zs.foldl (fun t (d, _, n) => t.set d n) u
        z.pc = u.pc ∧ z.fault = u.fault := by
      intro zs
      induction zs with
      | nil => exact fun _ => ⟨rfl,rfl⟩
      | cons x xs ih =>
        intro u
        exact ih (u.set x.1 x.2.2)
    obtain ⟨hpc,hf'⟩ := hframe (ds.zip cs) s
    exact ⟨hq,congrArg (·+1) hpc,hf'.trans hf,fun _ hb => (hb.write ds hwords).adv⟩

private theorem ordinary_input_impossible {L : Type} {e : Env Nat L}
    {ρ : Valuation} {P Q : StepOut L → Prop} {t : Transfer} {n : Nat}
    {args : List Term} {vs : List Value} (ht : (Access.ordinary t).Ok e ρ P Q)
    (hr : t.reply ⟨.load (.sp .global) 4 n, args⟩ = some vs) : False := by
  cases t with
  | load sp k addr v =>
    have hsp : sp = .sp .param := ht.1
    subst sp
    simp [Transfer.reply] at hr
  | store => contradiction

namespace Path

def lineOK (l : Line) : Prop :=
  match l with
  | (g, .ldNc k ..) => g = none ∧ k = 4
  | (_, .ld _ w ..) => w = .sp .param
  | _ => True

instance (l : Line) : Decidable (lineOK l) := by
  rcases l with ⟨g,i⟩
  cases i <;> unfold lineOK <;> infer_instance

private def config (reduce : Term → Term) (w : Nat) (xs : List Access) : Config where
  window := w
  reduce := reduce
  reply := fun _ cursor c => xs[cursor]?.bind (·.reply c)

/-- Check a straight path ending at a cut. The check uses the original code
for control and a common register port for both kinds of load. -/
def check (code : List Line) (reduce : Term → Term) (stop : Nat) (cut : Nat → Bank → Bool)
    (fuel pc : Nat) (b : Bank) (xs : List Access) : Bool :=
  (walk (config reduce 0 xs) (code.map portLine).toArray stop fuel pc b).any fun p =>
    p.log.countP (fun x => x.2.isSome) == xs.length && cut p.next p.bank

private theorem portInstr_eq {i : Instr Nat}
    (h : ¬∃ k ds a, i = .ldNc k ds a) : portInstr i = i := by
  cases i <;> first | rfl | exact (h ⟨_,_,_,rfl⟩).elim

private theorem port_not_input {l : Line} {args data : List (Src Nat)} {ds : List Nat}
    {n : Nat} (h : lineOK l) :
    port l.2 ≠ some ⟨.load (.sp .global) 4 n,args,data,ds⟩ := by
  rcases l with ⟨g,i⟩
  change port i ≠ _
  intro hp
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals simp_all [Port.mk.injEq, lineOK]

private theorem checked_move {L : Type} {e : Env Nat L} {s : State} {l : Line}
    {ρ : Valuation} {P Q : StepOut L → Prop} {b : Bank} {reduce : Term → Term}
    {xs : List Access} {cursor : Nat} {m : Move}
    (hc : e.code[s.pc]? = some l) (hok : lineOK l) (hwin : e.window = 0)
    (hs : Sound ρ reduce) (hb : Holds ρ b s) (hf : s.fault = false) (h0 : Q ⟨[],[]⟩)
    (ht : ∀ x ∈ xs, x.Ok e ρ P Q)
    (hm : move (config reduce 0 xs) e.code.length s.pc b (portLine l) cursor = some m) :
    (∃ r z, Valid e s r z) ∧
    (∀ r z, Valid e s r z → P r → Q r ∧ z.pc = m.next ∧ z.fault = false ∧ Holds ρ m.bank z) ∧
      ∀ k ds a, l = (none,.ldNc k ds a) →
        ∃ addr vs, .input addr vs ∈ xs ∧ ds.length = vs.length ∧ s.val e a = some (addr.eval ρ) := by
  classical
  obtain ⟨g,i⟩ := l
  by_cases hn : ∃ k ds a, i = .ldNc k ds a
  · obtain ⟨k,ds,a,rfl⟩ := hn
    obtain ⟨rfl,rfl⟩ : g = none ∧ k = 4 := hok
    simp only [move, portLine, portInstr, enabled, branch, silent, port, Option.bind_some,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨args,hreq,vs,hr,rfl⟩ := hm
    change xs[cursor]?.bind (·.reply _) = some vs at hr
    obtain ⟨x,hx,hrep⟩ := Option.bind_eq_some_iff.mp hr
    have hgood := ht x (List.mem_of_getElem? hx)
    cases x with
    | ordinary t => exact (ordinary_input_impossible hgood hrep).elim
    | input addr values =>
      simp only [Access.reply, Call.mk.injEq, Tag.load.injEq, true_and, and_true] at hrep
      split at hrep <;> try contradiction
      rename_i h
      obtain ⟨hlen,rfl⟩ := h
      have hv : values = vs := Option.some.inj hrep
      subst vs
      have hreq' := request_ok (e := e) hs hb (by rwa [hwin])
      have hval : s.val e a = some (addr.eval ρ) := by
        simpa only [List.mapM_cons, List.mapM_nil, Option.bind_some,
          Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, List.map_cons, List.map_nil,
          Option.some.injEq, List.singleton_inj, exists_eq_right] using hreq'.1
      obtain ⟨hcan,hpost⟩ := input_effect hgood hc hf hval hlen
      refine ⟨hcan,?_,?_⟩
      · intro r z hv hp
        obtain ⟨hq,hpc,hf',hb'⟩ := hpost r z hv hp
        exact ⟨hq,hpc,hf',hb' _ hb⟩
      · intro k ds' a' hh
        cases hh
        exact ⟨addr,values,List.mem_of_getElem? hx,hlen,hval⟩
  · have hm' := hm
    rw [show portLine (g,i) = (g,i) from congrArg (g, ·) (portInstr_eq hn)] at hm'
    have hnot : ∀ k ds a, (g,i) = (none,.ldNc k ds a) →
        ∃ addr vs, .input addr vs ∈ xs ∧ ds.length = vs.length ∧ s.val e a = some (addr.eval ρ) := by
      intro k ds a h
      exact (hn ⟨k,ds,a,congrArg Prod.snd h⟩).elim
    have hdir : Directed e s (config reduce 0 xs) := by intro a ha; contradiction
    rcases move_ok hwin.symm hs hb hf hc hdir hm' with
      ⟨_,hcan,hpost⟩ | ⟨c,ds,vs,_,hfire,hcall,hreply,hnxt,hbank⟩
    · exact ⟨hcan,(fun r z hv _ => by
        obtain ⟨rfl,hpc,hf',hb'⟩ := hpost r z hv
        exact ⟨h0,hpc,hf',hb'⟩),hnot⟩
    · obtain ⟨x,hx,hr⟩ := Option.bind_eq_some_iff.mp hreply
      have hgood := ht x (List.mem_of_getElem? hx)
      cases x with
      | ordinary t =>
        obtain ⟨hcan,hpost⟩ := Transfer.effect hgood.2 hr hcall hf hfire
        exact ⟨hcan,(fun r z hv hp => by
          obtain ⟨hq,hpc,hf',hb'⟩ := hpost r z hv hp
          exact ⟨hq,hpc.trans hnxt.symm,hf',hbank ▸ hb' _ hb⟩),hnot⟩
      | input addr values =>
        simp only [Access.reply] at hr
        split at hr <;> try contradiction
        rename_i h
        subst c
        obtain ⟨args,data,hport,_,_⟩ := hcall
        exact (port_not_input hok hport).elim

private theorem sound_walk {L : Type} {e : Env Nat L} {s : State}
    {ρ : Valuation} {P Q : StepOut L → Prop} {reduce : Term → Term} {xs : List Access}
    {stop fuel cursor n : Nat} {b : Bank} {p : Flow.Path} {cut : Nat → Bank → Bool}
    (h : walk (config reduce 0 xs) (e.code.map portLine).toArray stop fuel s.pc b cursor = some p)
    (hit : cut p.next p.bank) (hwin : e.window = 0)
    (hcode : ∀ l ∈ e.code, lineOK l)
    (hs : Sound ρ reduce) (hb : Holds ρ b s) (hf : s.fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ t ∈ xs, t.Ok e ρ P Q)
    (post : ∀ z b', cut z.pc b' → z.fault = false → Holds ρ b' z → BoundedFrom e P Q n z) :
    BoundedFrom e P Q (fuel+n) s := by
  induction fuel generalizing s b cursor p with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',l,m,hk,hcode',hm,hpath⟩ := walk_cases h
    cases Nat.succ.inj hk
    simp only [List.getElem?_toArray, List.getElem?_map] at hcode'
    obtain ⟨l',hl,rfl⟩ := Option.map_eq_some_iff.mp hcode'
    simp only [List.size_toArray, List.length_map] at hm
    obtain ⟨hcan,hstep,_⟩ := checked_move hl (hcode _ (List.mem_of_getElem? hl)) hwin hs hb hf h0 ht hm
    rw [Nat.succ_add]
    apply BoundedFrom.step hcan
    intro r z hv hp
    obtain ⟨hq,hpc,hf',hb'⟩ := hstep r z hv hp
    refine ⟨hq,?_⟩
    rcases hpath with ⟨_,_,p',hp',rfl⟩ | ⟨_,rfl⟩
    · rw [← hpc] at hp'
      exact ih hp' hit hb' hf'
    · exact (post z m.bank (by simpa only [hpc] using hit) hf' hb').mono (Nat.le_add_left _ _)

/-- The program counters and final register cut of a checked path in a
complete admitted lane run. The run supplies the actual choices. -/
private theorem reaches {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (x : Tape e rs)
    {P Q : StepOut L → Prop} {ρ : Valuation} {reduce : Term → Term}
    {xs : List Access} {stop fuel cursor i : Nat} {b : Bank} {p : Flow.Path}
    (hw : walk (config reduce 0 xs) (e.code.map portLine).toArray stop fuel (x.st i).pc b cursor = some p)
    (hwin : e.window = 0) (hcode : ∀ l ∈ e.code, lineOK l)
    (hs : Sound ρ reduce) (hb : Holds ρ b (x.st i)) (hf : (x.st i).fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ y ∈ xs, y.Ok e ρ P Q)
    (hP : ∀ r ∈ rs, P r) (hi : i ≤ rs.length) (he : Exited e (x.st rs.length)) :
    i+p.log.length ≤ rs.length ∧
    (∀ j pc c, p.log[j]? = some (pc,c) →
      (x.st (i+j)).pc = pc ∧ ∀ k ds a, e.code[pc]? = some (none,.ldNc k ds a) →
        ∃ addr vs, .input addr vs ∈ xs ∧ ds.length = vs.length ∧
          (x.st (i+j)).val e a = some (addr.eval ρ)) ∧
    (x.st (i+p.log.length)).pc = p.next ∧ (x.st (i+p.log.length)).fault = false ∧
    Holds ρ p.bank (x.st (i+p.log.length)) := by
  induction fuel generalizing i b cursor p with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',l,m,hk,hcode',hm,hpath⟩ := walk_cases hw
    cases Nat.succ.inj hk
    simp only [List.getElem?_toArray,List.getElem?_map] at hcode'
    obtain ⟨l',hl,rfl⟩ := Option.map_eq_some_iff.mp hcode'
    simp only [List.size_toArray,List.length_map] at hm
    have hi' : i < rs.length := hi.lt_of_ne (fun h => by rw [h,he] at hl; contradiction)
    obtain ⟨_,hstep,hload⟩ := checked_move hl (hcode _ (List.mem_of_getElem? hl)) hwin hs hb hf h0 ht hm
    obtain ⟨_,hpc,hf',hb'⟩ := hstep rs[i] (x.st (i+1)) (x.step (List.getElem?_eq_getElem hi'))
      (hP _ (List.getElem_mem hi'))
    rcases hpath with ⟨_,_,p',hp',rfl⟩ | ⟨_,rfl⟩
    · rw [← hpc] at hp'
      obtain ⟨hlen,pcs,hend,hfault,hbank⟩ := ih hp' hb' hf' (Nat.succ_le_of_lt hi')
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm p'.log.length 1] using hlen,
        ?_,?_⟩
      · rintro (_|j) pc c h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨rfl,?_⟩
          intro k ds a hc
          exact hload k ds a (Option.some.inj (hl.symm.trans hc))
        · rw [show i+(j+1) = i+1+j by omega]
          exact pcs _ _ _ h
      · simp only [List.length_cons]
        rw [show i+(p'.log.length+1) = i+1+p'.log.length by omega]
        exact ⟨hend,hfault,hbank⟩
    · refine ⟨Nat.succ_le_of_lt hi',?_,hpc,hf',hb'⟩
      rintro (_|j) pc c h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨rfl,?_⟩
        intro k ds a hc
        exact hload k ds a (Option.some.inj (hl.symm.trans hc))
      · simp at h

/-- A checked path's list of program counters, before its continuation. -/
def counters (code : List Line) (reduce : Term → Term) (stop fuel pc : Nat)
    (b : Bank) (xs : List Access) : Option (List Nat) :=
  (walk (config reduce 0 xs) (code.map portLine).toArray stop fuel pc b).map
    (fun p => p.log.map Prod.fst)

theorem counters_exist {code : List Line} {reduce : Term → Term} {stop fuel pc : Nat}
    {b : Bank} {xs : List Access} {cut : Nat → Bank → Bool}
    (hc : check code reduce stop cut fuel pc b xs) :
    ∃ pcs, counters code reduce stop fuel pc b xs = some pcs := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨p,hw,_⟩ := hc
  exact ⟨p.log.map Prod.fst,by simp only [counters,hw,Option.map_some]⟩

theorem follow {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (x : Tape e rs)
    {P Q : StepOut L → Prop} {ρ : Valuation} {reduce : Term → Term}
    {xs : List Access} {stop fuel i : Nat} {b : Bank} {cut : Nat → Bank → Bool} {pcs : List Nat}
    (hc : check e.code reduce stop cut fuel (x.st i).pc b xs)
    (hr : counters e.code reduce stop fuel (x.st i).pc b xs = some pcs)
    (hwin : e.window = 0) (hcode : ∀ l ∈ e.code, lineOK l)
    (hs : Sound ρ reduce) (hb : Holds ρ b (x.st i)) (hf : (x.st i).fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ y ∈ xs, y.Ok e ρ P Q)
    (hP : ∀ r ∈ rs, P r) (hi : i ≤ rs.length) (he : Exited e (x.st rs.length)) :
    i+pcs.length ≤ rs.length ∧
    (∀ j pc, pcs[j]? = some pc →
      (x.st (i+j)).pc = pc ∧ ∀ k ds a, e.code[pc]? = some (none,.ldNc k ds a) →
        ∃ addr vs, .input addr vs ∈ xs ∧ ds.length = vs.length ∧
          (x.st (i+j)).val e a = some (addr.eval ρ)) ∧
    ∃ b', cut (x.st (i+pcs.length)).pc b' ∧ (x.st (i+pcs.length)).fault = false ∧
      Holds ρ b' (x.st (i+pcs.length)) := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨p,hw,_,hit⟩ := hc
  obtain ⟨hl,hpcs,hpc,hfault,hbank⟩ := reaches x hw hwin hcode hs hb hf h0 ht hP hi he
  rw [counters,hw,Option.map_some] at hr
  obtain rfl := Option.some.inj hr
  simp only [List.length_map]
  refine ⟨hl,?_,p.bank,by rw [hpc]; exact hit,hfault,hbank⟩
  intro j pc hj
  obtain ⟨⟨pc',c⟩,hj',rfl⟩ := Option.map_eq_some_iff.mp (by rwa [List.getElem?_map] at hj)
  exact hpcs _ _ _ hj'

/-- Real runs follow the checked segment whenever the input records carry
the specified words. Every prefix can progress or has already exited. -/
theorem sound {L : Type} {e : Env Nat L} {s : State} {ρ : Valuation}
    {P Q : StepOut L → Prop} {reduce : Term → Term} {xs : List Access}
    {stop fuel n : Nat} {b : Bank} {cut : Nat → Bank → Bool}
    (h : check e.code reduce stop cut fuel s.pc b xs)
    (hwin : e.window = 0) (hcode : ∀ l ∈ e.code, lineOK l)
    (hs : Sound ρ reduce) (hb : Holds ρ b s) (hf : s.fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ t ∈ xs, t.Ok e ρ P Q)
    (post : ∀ z b', cut z.pc b' → z.fault = false → Holds ρ b' z → BoundedFrom e P Q n z) :
    BoundedFrom e P Q (fuel+n) s := by
  simp only [check, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨_,hw,_,hit⟩ := h
  exact sound_walk hw hit hwin hcode hs hb hf h0 ht post

end Path
end Lachesis.SealKV
