import Proofs.Kit.Barriers.Visits.Single
import Proofs.Kit.Barriers.Visits.Allocator
import Proofs.Kit.Launch
import Proofs.Kit.Warp.Protect
import Proofs.Kit.RegisterRound

/-! # The resource record of one register round per warp group -/

namespace Lachesis.Flow.Barriers.Register

open Exec.Protocol Front Prog Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {s s' : State} {c g i k j : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} {a b : E}
  {site : Nat → Nat}

def station (site : Nat → Nat) : Station :=
  ⟨fun r => site (r/4),fun z => z matches .setmaxnreg⟩

theorem pc : (station site).atThread t = site (t.2.val/128) := by
  change site (t.2.val/32/4) = _
  rw [Nat.div_div_eq_div_mul]

private theorem mask (hw : ℓ.nthreads%128 = 0) :
    ((ℓ.prog d).env t).wgLanes = 2^128-1 := by
  change (((List.range 128).filter fun k => t.2.val/128 * 128 + k < ℓ.nthreads).map (2^·)).sum = _
  rw [List.filter_eq_self.2 (by
    intro k hk
    apply decide_eq_true
    have := List.mem_range.mp hk
    have := t.2.isLt
    omega),sum_two_pow]

def post (c g p n : Nat) (u : Val) : Ev Loc :=
  .acc ⟨[.wg c g],.rmw .weak (.wg p n (2^128-1)) none u⟩

theorem effect (hw : ℓ.nthreads%128 = 0)
    (action : Took ((ℓ.prog d).env t) s .setmaxnreg r s') :
    r.unit = [] ∧ (∃ mt u, r.own = syncEvs ((ℓ.prog d).env t) s 0 false mt ++
      [[post t.1 (t.2.val/128) s.pc (t.2.val%128) u]]) ∨
    r.unit = [] ∧ s'.fault = true ∧ ∃ choices, r.own = [[meetEv ((ℓ.prog d).env t) s 0 choices]] := by
  obtain ⟨⟨mt,u⟩,h⟩ := action
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,show ((ℓ.prog d).env t).wg = some (.wg t.1 (t.2.val/128)) from rfl,
    Option.bind_some] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact .inl ⟨rfl,mt,u,by rw [mask hw]; rfl⟩
  exact .inr ⟨rfl,rfl,_,rfl⟩

theorem resource (hp : d.paired = false) (hw : ℓ.nthreads%128 = 0) (step : Valid ((ℓ.prog d).env t) s r s') :
    (∀ {k j : Nat} {x : Ev Loc}, (r.own[k]?).bind (·[j]?) = some x → Loc.wg c g ∈ x.fp →
      c = t.1.val ∧ g = t.2.val/128 ∧ k = 2 ∧ j = 0 ∧
      (∃ h, d.body[s.pc]? = some (h,.setmaxnreg) ∧ Guard.eval ((ℓ.prog d).env t) s h = some true) ∧
      ∃ u, x = post c g s.pc (t.2.val%128) u) ∧
    ∀ {i j : Nat} {x : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some x → Loc.wg c g ∉ x.fp := by
  obtain ⟨_,h,z,line,facts⟩ := stepFacts step
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨take,action⟩|⟨_,rfl,_⟩
  swap
  · simp
  by_cases reg : z = .setmaxnreg
  swap
  · have miss := other_than_group (c := c) (g := g) hp reg action
    refine ⟨?_,miss.2⟩
    intro k j x atK hit
    cases x <;> try contradiction
    case acc => exact (miss.1 atK hit).elim
    case meet =>
      obtain ⟨_,_,eq,_⟩ := facts.meet _ _ _ ⟨k,j,atK⟩
      simp [Ev.fp,eq,env_meet] at hit
  subst z
  rcases effect hw action with ⟨none,mt,u,own⟩|⟨none,_,_,own⟩
  · refine ⟨?_,by simp [none]⟩
    intro k j x atK hit
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [own,syncEvs,meetEv] at atK
    all_goals subst x; simp [post,Ev.fp,env_meet] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨rfl,rfl,rfl,rfl,⟨h,line,take⟩,_,rfl⟩
  refine ⟨?_,by simp [none]⟩
  intro k j x atK hit
  cases k <;> cases j <;> simp [own,meetEv] at atK
  subst x
  simp [Ev.fp,env_meet] at hit

/-!
## Partial and complete register rounds

A live join suffices to rule out cancellation for its entire CTA.
The coherence argument is the existing one over the group's actual
set of events. No order among different warp arrivals is required.
-/

section

private def bit (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (a : E) :=
  ((G.thOf a).map (fun t => t.2.val%128)).getD 0

variable (hp : d.paired = false) (hw : ℓ.nthreads%128 = 0) (R : (station site).Required tape)
  (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))

include hp hw R hn in
private theorem join (ni : ¬G.IsInit a) (hit : G.In a (.wg c g)) :
    ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ i u, t.1.val = c ∧ t.2.val/128 = g ∧
      t.2.val%128 = bit G a ∧ i < (runs t).length ∧ ((tape t).st i).pc = (station site).atThread t ∧
      name a = .own t i 2 0 ∧
      G.ev a = .own t (t,i) 2 (post c g (site g) (bit G a) u) := by
  cases ev : G.ev a with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,h,ha,_,eq⟩ := unit_name hn ev
    have same := congrArg Access.fp eq
    change y.fp = o.fp at same
    simp only [Exec.In,Exec.fp,ev,same] at hit
    exact ((resource hp hw ((tape t).step h)).2 ha hit).elim
  | own t rec k x =>
    obtain ⟨i,j,rfl,tag,own⟩ := own_name hn ev
    obtain ⟨r,atI,h⟩ := Option.bind_eq_some_iff.mp own
    simp only [Exec.In,Exec.fp,ev] at hit
    obtain ⟨rfl,rfl,rfl,rfl,⟨p,line,take⟩,u,rfl⟩ := (resource hp hw ((tape t).step atI)).1 h hit
    have lt := (List.getElem?_eq_some_iff.mp atI).1
    have eq := R.only lt line take rfl
    have slot : bit G a = t.2.val%128 := by simp [bit,Exec.thOf,ev]
    exact ⟨t,i,u,rfl,rfl,slot.symm,lt,eq,tag,by rw [slot,eq,pc]⟩

include hw R in
private theorem released (end_ : Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))
    (he : (ℓ.prog d).Executes runs G) :
    ∃ a, ¬G.IsInit a ∧ G.In a (.wg t.1 (t.2.val/128)) ∧ bit G a = t.2.val%128 := by
  obtain ⟨i,lt,same,live⟩ := R.reached end_
  obtain ⟨z,line,want⟩ := R.line t
  have eq : z = .setmaxnreg := by cases z <;> first | rfl | contradiction
  subst z
  rw [←same] at line
  have step := (tape t).step (List.getElem?_eq_getElem lt)
  have x := took (e := (ℓ.prog d).env t) line rfl ((tape t).fault_free lt) step
  rcases effect hw x with ⟨_,mt,u,shape⟩ | ⟨_,bad,_⟩
  · obtain ⟨b,atB⟩ := he.own_of (k := 2) (j := 0)
      (x := post t.1 (t.2.val/128) ((tape t).st i).pc (t.2.val%128) u)
      (List.getElem?_eq_getElem lt) (by rw [shape]; rfl)
    exact ⟨b,Exec.not_init_own atB,by simp [Exec.In,Exec.fp,atB,post,Ev.fp],by simp [bit,Exec.thOf,atB]⟩
  exact (Bool.false_ne_true (live.symm.trans bad)).elim

variable (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
  (ha : G.Admitted)
  (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
    Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))

include hp hw R hr he ha prefer

theorem protect (c g : Nat) :
    G.Protected (.wg c g) ((ℓ.prog d).Complete runs) := by
  classical
  obtain ⟨name,inj,_,naming,_⟩ := he.upTo
  let joinAt := fun {a : E} (hi : ¬G.IsInit a) (hl : G.In a (.wg c g)) => join hp hw R naming hi hl
  have fin : {a | ¬G.IsInit a ∧ G.In a (.wg c g)}.Finite :=
    he.upTo.finite_own fun _ ⟨hi,hl⟩ => by
      obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := joinAt hi hl
      exact ⟨_,_,_,_,ev⟩
  let A := fin.toFinset
  have mem {a} : a ∈ A ↔ ¬G.IsInit a ∧ G.In a (.wg c g) := by simp [A]
  have start : ∀ x, G.IsInit x → G.In x (.wg c g) → G.wv x = .wg 0 0 := by
    rintro x ⟨p,u,e⟩ hx
    obtain rfl : Loc.wg c g = p := by simpa [Exec.In,Exec.fp,e] using hx
    rw [Exec.wv,e]
    exact he.initial_value e
  have one : Set.InjOn (bit G) ↑A := by
    intro a am b bm eq
    obtain ⟨t,i,_,ht,hg,hv,lt,p,l,_⟩ := joinAt (mem.mp am).1 (mem.mp am).2
    obtain ⟨u,j,_,hu,hg',hu',le,q,r,_⟩ := joinAt (mem.mp bm).1 (mem.mp bm).2
    have same : u = t := Prod.ext (Fin.ext (hu.trans ht.symm)) (Fin.ext (by omega))
    subst u
    obtain rfl := R.once p q lt le
    exact inj (l.trans r.symm)
  obtain ⟨defined,last⟩ := Exec.register_round (A := A) (l := .wg c g) (site := site g)
    (mask := 2^128-1) (bit := bit G) ha start
    (fun _ _ hl => or_iff_not_imp_left.mpr fun hi => mem.mpr ⟨hi,hl⟩)
    (fun _ h => by
      obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := joinAt (mem.mp h).1 (mem.mp h).2
      exact ⟨_,_,_,_,ev⟩)
    (fun _ h => by
      obtain ⟨_,_,_,_,_,eq,_,_,_,_⟩ := joinAt (mem.mp h).1 (mem.mp h).2
      rw [←eq,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.mod_lt _ (by decide))) one
  have obj {a} (hi : ¬G.IsInit a) (hl : G.In a (.wg c g)) : G.Reads a ∧ G.obj a := by
    obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := joinAt hi hl
    simp [Exec.Reads,Exec.obj,Exec.acc?,ev,post,Op.reads,Op.obj,Upd.obj]
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => obj hi hl) ?_
    (fun hi hl => defined _ (mem.mpr ⟨hi,hl⟩)) ?_
  · intro a b _ _ hi hj hl hl'
    obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := joinAt hi hl
    obtain ⟨_,_,_,_,_,_,_,_,_,e'⟩ := joinAt hj hl'
    exact .inr ⟨(obj hi hl).2,(obj hj hl').2,
      by simp [Exec.SameFp,Exec.In,Exec.fp,e,e',post,Ev.fp]⟩
  intro complete a _ hi hl final
  suffices G.wv a = .wg 0 0 by rw [this]; rfl
  refine last ?_ a (mem.mpr ⟨hi,hl⟩) final
  intro n bitok
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at bitok
  obtain ⟨t,i,_,hc,hg,_,_,_,_,ev⟩ := joinAt hi hl
  let u : Fin ℓ.nctas × Fin ℓ.nthreads := (t.1,⟨128*g+n,by have := t.2.isLt; omega⟩)
  have group : u.2.val/128 = g := by change (128*g+n)/128 = g; omega
  have low : u.2.val%128 = n := by change (128*g+n)%128 = n; omega
  obtain ⟨s,run,exit|⟨v,k,cancel⟩⟩ := complete u
  · obtain ⟨b,init,hit,eq⟩ := released hw R (prefer u ⟨s,run,exit⟩) he
    rw [show u.1.val = c from hc,group] at hit
    exact ⟨b,mem.mpr ⟨init,hit⟩,eq.trans low⟩
  exact (hr.2.2.live (he.started ev) cancel).elim

end

end Lachesis.Flow.Barriers.Register
