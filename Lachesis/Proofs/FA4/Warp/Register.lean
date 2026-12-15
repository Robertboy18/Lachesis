import Proofs.FA4.Warp.Records
import Proofs.Kit.RegisterRound

/-! # Register rounds

The checked trace lists one setmaxnreg on each lane's entry path.
The complete execution has all lanes of each warpgroup, regardless of
the order of the arrivals.
-/

namespace Lachesis.FA4.Meetings

open Lachesis.Front Lachesis.Flow Lachesis.Warp
open Cut (Slice)

def site (g : Nat) : Nat := if g < 2 then 1113 else if g = 2 then 3460 else 159

def inspect : Cut.Check := fun a l =>
  ((a.stage != .entry) || l.any (fun z => z.1 == site (a.t/128))) &&
  l.all (fun z => (z.2.map Call.tag == some .setmaxnreg) ==
    (a.stage == .entry && z.1 == site (a.t/128)))

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {v v' : State} {r : StepOut Loc} {s : Slice}
  {l : Log} {c : Call} {pc i k j : Nat} {e : Ev Loc}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {a : E} {cta g : Nat}

def Join (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (a : E) : Prop :=
  ∃ (t : Thread ℓ) (i : Nat) (u : Val), i < (runs t).length ∧
    f.pos t i = ⟨0,0,site (t.2.val/128)⟩ ∧
    G.ev a = .own t (t,i) 2 (.acc ⟨[.wg t.1 (t.2.val/128)],
      .rmw .weak (.wg (site (t.2.val/128)) (t.2.val%128) (2^128-1)) none u⟩)

def Scope (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ {a c g}, ¬G.IsInit a → G.In a (.wg c g) → Join f G a

private theorem mask (hb : ℓ.nthreads = 512) :
    ((ℓ.prog d).env t).wgLanes = 2^128-1 := by
  change (((List.range 128).filter fun k => t.2.val/128 * 128 + k < ℓ.nthreads).map (2^·)).sum = _
  rw [List.filter_eq_self.2 (by
    intro k hk
    apply decide_eq_true
    have := List.mem_range.mp hk
    have := t.2.isLt
    omega),sum_two_pow]

private theorem position {o : Option Call} (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l)
    (hm : (pc,o) ∈ l) :
    o.map Call.tag = some .setmaxnreg ↔ s.pos pc = ⟨0,0,site (t.2.val/128)⟩ := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at hi
  have ha := hi.2 (pc,o) hm
  have hb : s.stage (passes ℓ t.1) (keys ℓ) = .entry ↔ s.o = 0 := by
    unfold Slice.stage
    split_ifs <;> simp_all
  simp only [beq_iff_eq,Slice.frame] at ha
  rw [Bool.eq_iff_iff] at ha
  simp only [beq_iff_eq,Bool.and_eq_true,hb] at ha
  rw [ha]
  simp only [Slice.pos,Point.mk.injEq]
  obtain ⟨_,_,_,hh⟩ := hs
  omega

theorem Record.join (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (runs t)[i]? = some r) (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l)
    (hm : (pc,some c) ∈ l) (hp : f.pos t i = s.pos pc) (hpc : v.pc = pc)
    (h : Record d t v c.tag r v') (he : G.ev a = .own t (t,i) k e)
    (ho : (r.own[k]?).bind (·[j]?) = some e) (hl : G.In a (.wg cta g)) : Join f G a := by
  rcases h.own ho with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨ht,rfl,rfl,u,rfl⟩
  all_goals try simp [Exec.In,Exec.fp,he,Ev.fp,meetEv,env_meet] at hl
  have hx := (position hs hi hm).mp (by simp [ht])
  have hc' : v.pc = site (t.2.val/128) := hpc.trans (congrArg Point.pc hx)
  exact ⟨t,i,u,(List.getElem?_eq_some_iff.mp hr).1,hp.trans hx,
    by rw [he,regAt,hc',mask (hc.threads hd)]⟩

private theorem required (view : Cut.View inspect d f) (t : Thread ℓ) :
    f.Prior d t ⟨0,0,site (t.2.val/128)⟩ := by
  obtain ⟨l,hi,hl⟩ := view.visit t .first (Slice.first_valid ..)
  simp only [inspect,Slice.frame,Slice.first,Slice.stage,ite_true,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hi
  obtain ⟨z,hz,hp⟩ := hi.1
  rw [←hp]
  exact hl z hz

private theorem at_site (view : Cut.View inspect d f)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = ⟨0,0,site (t.2.val/128)⟩) :
    ∃ v u, v.pc = site (t.2.val/128) ∧ r.own[2]? = some [regAt t v ((ℓ.prog d).env t).wgLanes u] := by
  obtain ⟨s,l,pc,o,b,v,v',hs,hi,_,hm,ha,hpc,_,he,hv,hf⟩ := view.step hr
  have heq := ha.symm.trans hp
  have ht := (position hs hi hm).mpr heq
  have hfree := hf (by rw [ht]; decide) (by rw [ht]; decide)
  obtain ⟨c,rfl,hc⟩ := Option.map_eq_some_iff.mp ht
  have ht' : handles (c.eval (s.word ℓ b t.1)).tag := by change handles c.tag; rw [hc]; rfl
  have hr' := record (c := c.eval (s.word ℓ b t.1)) he ht' hv
  rw [show (c.eval (s.word ℓ b t.1)).tag = .setmaxnreg from hc] at hr'
  cases hr' with
  | fault _ _ h => exact absurd h (by rw [hfree]; decide)
  | sync _ _ _ h => exact (h rfl).elim
  | reg mt u _ => exact ⟨v,u,hpc.trans (congrArg Point.pc heq),rfl⟩

def bit (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (a : E) : Nat :=
  ((G.thOf a).map (fun t => t.2.val%128)).getD 0

private theorem one (h : Join f G a) (hl : G.In a (.wg cta g)) :
    ∃ t : Thread ℓ, ∃ i u, t.1.val = cta ∧ t.2.val/128 = g ∧ t.2.val%128 = bit G a ∧
      i < (runs t).length ∧ f.pos t i = ⟨0,0,site g⟩ ∧
      G.ev a = .own t (t,i) 2 (.acc ⟨[.wg cta g],
        .rmw .weak (.wg (site g) (bit G a) (2^128-1)) none u⟩) := by
  obtain ⟨t,i,u,hi,hp,he⟩ := h
  simp [Exec.In,Exec.fp,he,Ev.fp] at hl
  obtain ⟨rfl,rfl⟩ := hl
  exact ⟨t,i,u,rfl,rfl,by simp [bit,Exec.thOf,he],hi,hp,by simp [bit,Exec.thOf,he]⟩

theorem Join.modifies (h : Join f G a) : G.Writes a ∧ G.Reads a ∧ G.obj a := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  simp [Exec.Writes,Exec.Reads,Exec.obj,Exec.acc?,he,Op.writes,Op.reads,Op.obj,Upd.obj]

theorem Join.atomic {b : E} (h : Join f G a) (h' : Join f G b)
    (hl : G.In a (.wg cta g)) (hl' : G.In b (.wg cta g)) : G.AtomicWith a b := by
  refine .inr ⟨h.modifies.2.2,h'.modifies.2.2,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := one h hl
  obtain ⟨_,_,_,_,_,_,_,_,he'⟩ := one h' hl'
  simp [Exec.SameFp,Exec.In,Exec.fp,he,he',Ev.fp]

private theorem unique {b : E} (view : Cut.View inspect d f)
    (hx : (ℓ.prog d).Executes runs G) (h : Join f G a) (h' : Join f G b)
    (hl : G.In a (.wg cta g)) (hl' : G.In b (.wg cta g)) (hb : bit G a = bit G b) : a = b := by
  obtain ⟨t,i,_,ht,hg,hb',hi,hp,he⟩ := one h hl
  obtain ⟨u,j,_,hu,hg',hb'',hj,hp',he'⟩ := one h' hl'
  have hut : u = t := Prod.ext (Fin.ext (hu.trans ht.symm)) (Fin.ext (by omega))
  subst u
  obtain rfl := hg
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,_,_,h2⟩ := at_site view hr hp
  have ha : Protocol.At f G t ⟨0,0,site (t.2.val/128)⟩ 2 a := ⟨i,_,hi,hp,he⟩
  exact ha.same_event ⟨j,_,hj,hp',he'⟩ hx.upTo hr hp h2

private theorem initial (hx : (ℓ.prog d).Executes runs G)
    (hi : G.IsInit a) (hl : G.In a (.wg cta g)) : G.wv a = .wg 0 0 := by
  obtain ⟨p,u,he⟩ := hi
  obtain rfl : Loc.wg cta g = p := by simpa [Exec.In,Exec.fp,he] using hl
  rw [Exec.wv,he]
  exact hx.initial_value he

theorem Scope.round (scope : Scope f G) (view : Cut.View inspect d f)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (hi : ¬G.IsInit a) (hl : G.In a (.wg cta g)) :
    (∀ op ∈ G.acc? a, op.2.defined) ∧
    (ℓ.nthreads = 512 → (ℓ.prog d).Complete runs → (∀ t, ((ℓ.prog d).env t).NoCancel) →
      (∀ b, ¬G.co a b) → G.wv a = .wg 0 0) := by
  classical
  have hfin : {b | ¬G.IsInit b ∧ G.In b (.wg cta g)}.Finite :=
    hx.upTo.finite_own fun b ⟨hi,hl⟩ => by
      obtain ⟨_,_,_,_,_,he⟩ := scope hi hl
      exact ⟨_,_,_,_,he⟩
  let A := hfin.toFinset
  have mem {b} : b ∈ A ↔ ¬G.IsInit b ∧ G.In b (.wg cta g) := by simp [A]
  have ma := mem.mpr ⟨hi,hl⟩
  have hh {b} (h : b ∈ A) := scope (mem.mp h).1 (mem.mp h).2
  have hu : Set.InjOn (bit G) ↑A := fun _ h _ h' he =>
    unique view hx (hh h) (hh h') (mem.mp h).2 (mem.mp h').2 he
  obtain ⟨hdef,hend⟩ := Exec.register_round (A := A) (l := .wg cta g) (site := site g)
    (mask := 2^128-1) (bit := bit G) ha (fun _ => initial hx)
    (fun _ _ hb => or_iff_not_imp_left.mpr fun h => mem.mpr ⟨h,hb⟩)
    (fun b h => by
      obtain ⟨_,_,_,_,_,_,_,_,he⟩ := one (hh h) (mem.mp h).2
      exact ⟨_,_,_,_,he⟩)
    (fun b h => by
      obtain ⟨_,_,_,_,_,he,_⟩ := one (hh h) (mem.mp h).2
      rw [←he,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.mod_lt _ (by decide))) hu
  refine ⟨hdef a ma,?_⟩
  intro hblock hc hn hlast
  refine hend ?_ a ma hlast
  intro n hbit
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hbit
  obtain ⟨t,_,_,ht,hg,_⟩ := one (scope hi hl) hl
  let u : Thread ℓ := (t.1,⟨128*g+n,by have := t.2.isLt; omega⟩)
  have hu : u.2.val/128 = g := by change (128*g+n)/128 = g; omega
  have hu' : u.2.val%128 = n := by change (128*g+n)%128 = n; omega
  obtain ⟨z,hz,he⟩ := hc.run (hc.not_cancels hn) u
  obtain ⟨i,hi,hp⟩ := (required view u).exit hz he
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨v,w,_,h2⟩ := at_site view hr hp
  obtain ⟨b,hb⟩ := hx.own_of (x := regAt u v ((ℓ.prog d).env u).wgLanes w)
    (k := 2) (j := 0) hr (by rw [h2]; rfl)
  exact ⟨b,mem.mpr ⟨Exec.not_init_own hb,by simp [Exec.In,Exec.fp,hb,regAt,Ev.fp,hu,show u.1.val = cta from ht]⟩,
    by simp [bit,Exec.thOf,hb,hu']⟩

theorem Scope.defined (scope : Scope f G) (view : Cut.View inspect d f)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (hi : ¬G.IsInit a) (hl : G.In a (.wg cta g)) : ∀ op ∈ G.acc? a, op.2.defined :=
  (scope.round view hx ha hi hl).1

theorem Scope.owed (scope : Scope f G) (view : Cut.View inspect d f)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (hi : ¬G.IsInit a) (hl : G.In a (.wg cta g)) (hb : ℓ.nthreads = 512)
    (hc : (ℓ.prog d).Complete runs) (hn : ∀ t, ((ℓ.prog d).env t).NoCancel)
    (hlast : ∀ b, ¬G.co a b) : (G.wv a).owed = false := by
  rw [(scope.round view hx ha hi hl).2 hb hc hn hlast]
  rfl

end Lachesis.FA4.Meetings
