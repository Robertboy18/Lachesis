import Proofs.Kit.Barriers.Handles.Publication
import Proofs.Kit.Warp.Protect

/-!
# Relinquishing the permit and freeing the grant

The allocator keeps the original extent when its permit is
relinquished. The deallocation uses the address read from the slot.
-/

namespace Lachesis.Flow.Barriers.GrantSlot

open Front Prog Warp Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j p k c : Nat} {r : StepOut Loc}
  {l : Loc} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e w : E}

variable {o n : Nat} {val : Val}
  (A : a.Evidence v b tape) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)

section

include A he ha

theorem Evidence.surrender (visit : a.Visit tape c a.permit) :
    ∃ e o k, a.Granted v b tape G c o k ∧ a.Change tape G c a.permit e (held o k 0) := by
  have order := A.lines.order
  obtain ⟨_,o,k,grant,h⟩ := A.granted he ha
    (A.prior visit (q := a.grant) (by simp [sites]) (by omega))
  obtain ⟨t,i,r,rfl,owner,pc,atI,ok⟩ := visit
  have lead := (full_leader (d := d) (t := t) A.width).mpr (by omega)
  have line := A.lines.drop
  rw [←pc] at line
  have lim := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨⟨mt,y,_,_⟩,step⟩ := took line rfl ((tape t).fault_free lim) ((tape t).step atI)
  simp only [Instr.step,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Env.peerWait_unpaired (env_pair A.unpaired t),Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨_,stages,own⟩ := (taken step).2 ok
  rw [ite_eq_left lead] at stages
  cases stages
  obtain ⟨e,ev⟩ := he.own_of (k := 2) (j := 0)
    (x := .acc ⟨[.alloc t.1],.rmw .weak .relinquish none y⟩) atI (by rw [own]; rfl)
  have mark : a.Mark tape G t.1 a.permit e := ⟨_,_,_,rfl,owner,pc,ev,List.mem_singleton_self _⟩
  obtain rfl := A.read_last he ha h mark ev (.inl ⟨rfl,rfl⟩)
  exact ⟨e,o,k,grant,changed mark ev rfl rfl rfl⟩

omit A he ha in
theorem restore (bound : o < 16) :
    (Upd.dealloc (32*o) k).eval (.tmem (held o k 0)) =
      some (.tmem {TmemState.init with cap := 0}) := by
  have count : o < (List.replicate allocUnits 0).length := by
    simpa [allocUnits,tmemCols,unitCols] using bound
  have index : 32*o / unitCols = o := by unfold unitCols; omega
  have aligned : 32*o % unitCols = 0 := by unfold unitCols; omega
  have holds : (held o k 0).holds (32*o) k := by
    simp [TmemState.holds,held,TmemState.init,index,aligned,List.getElem?_set_self count]
  rw [Upd.eval,if_pos holds]
  simp only [held,TmemState.init,index,List.set_set,List.set_replicate_self]

variable {id : BarId} (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)
include fresh delivery

theorem Evidence.freed (visit : a.Visit tape c a.free) :
    ∃ e, a.Change tape G c a.free e {TmemState.init with cap := 0} := by
  obtain ⟨_,o,k,grant,h⟩ := A.surrender he ha
    (A.prior visit (q := a.permit) (by simp [sites]) A.lines.order.2.2.2)
  obtain ⟨t,i,r,rfl,owner,pc,atI,ok⟩ := visit
  have lead := (full_leader (d := d) (t := t) A.width).mpr (by omega)
  obtain ⟨size,line⟩ := A.lines.release
  rw [←pc] at line
  have lim := (List.getElem?_eq_some_iff.mp atI).1
  have live := (tape t).fault_free lim
  obtain ⟨_,n,slot,ret⟩ := A.register he ha fresh delivery (t := t) (by omega) lim.le live pc
  obtain ⟨_,stored⟩ := grant.store
  have addr : ((tape t).st i).val ((ℓ.prog d).env t) (.reg a.dst) = some (32*o) := by
    have := grant.limit
    rw [(A.unique he slot stored).2,Nat.mod_eq_of_lt (by omega)] at ret
    exact ret
  obtain ⟨_,values,allow⟩ := A.seen lim line rfl rfl
  obtain ⟨width,hw,rfl⟩ := mapM_one values
  have eq : width = a.columns := by
    simpa [parameters] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allow).1).2)
  subst width
  obtain ⟨⟨mt,y,u,_,_⟩,step⟩ := took line rfl live ((tape t).step atI)
  simp only [Instr.step,addr,hw,grant.size,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Env.peerWait_unpaired (env_pair A.unpaired t),Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨_,stages,own⟩ := (taken step).2 ok
  simp only [lead,ite_true,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at stages
  obtain ⟨_,_,rfl⟩ := stages
  obtain ⟨e,ev⟩ := he.own_of (k := 2) (j := 0)
    (x := .acc ⟨[.alloc t.1],.rmw .weak (.dealloc (32*o) k) none y⟩) atI (by rw [own]; rfl)
  have mark : a.Mark tape G t.1 a.free e := ⟨_,_,_,rfl,owner,pc,ev,List.mem_singleton_self _⟩
  obtain rfl := A.read_last he ha h mark ev (.inr ⟨rfl,rfl⟩)
  have result := restore (o := o) (k := k) (by have := grant.limit; have := grant.positive; omega)
  exact ⟨e,changed mark ev rfl (by simp [Op.defined,result]) result⟩

end

/-! ## Defined transitions and no allocation debt -/

section

variable {id : BarId} (fresh : FreshBarrier d.body a.barrier a.grant id) (delivery : Delivers ℓ G)

include A he ha fresh delivery

theorem Evidence.follow (ni : ¬G.IsInit e) (hit : G.In e (.alloc c)) :
    ∃ p s, a.Change tape G c p e s ∧ (p = a.grant ∨ p = a.permit ∨ p = a.free) := by
  rcases A.position he ni hit with m|m|m
  · obtain ⟨_,_,_,_,h⟩ := A.granted he ha (m.visit he)
    cases (A.compare he ha h.atSite m (by simp [sites])).1 rfl
    exact ⟨_,_,h,.inl rfl⟩
  · obtain ⟨_,_,_,_,h⟩ := A.surrender he ha (m.visit he)
    cases (A.compare he ha h.atSite m (by simp [sites])).1 rfl
    exact ⟨_,_,h,.inr (.inl rfl)⟩
  obtain ⟨_,h⟩ := A.freed he ha fresh delivery (m.visit he)
  cases (A.compare he ha h.atSite m (by simp [sites])).1 rfl
  exact ⟨_,_,h,.inr (.inr rfl)⟩

theorem Evidence.allocator (hr : (ℓ.prog d).Runs runs)
    (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))
    (c : Nat) : G.Protected (.alloc c) ((ℓ.prog d).Complete runs) := by
  refine .resource (by rw [he.space]; rfl) ?_ ?_ ?_ ?_
  · intro e _ ni hit
    obtain ⟨_,_,h,_⟩ := A.follow he ha fresh delivery ni hit
    exact ⟨h.reads,h.obj⟩
  · intro e f _ _ ni ni' hit hit'
    obtain ⟨_,_,h,_⟩ := A.follow he ha fresh delivery ni hit
    obtain ⟨_,_,r,_⟩ := A.follow he ha fresh delivery ni' hit'
    exact .inr ⟨h.obj,r.obj,by simp [Exec.SameFp,Exec.In,h.fp,r.fp]⟩
  · intro e ni hit
    obtain ⟨_,_,h,_⟩ := A.follow he ha fresh delivery ni hit
    exact h.defined
  intro complete e write ni hit final
  obtain ⟨p,_,h,loc⟩ := A.follow he ha fresh delivery ni hit
  obtain ⟨t,i,_,home,owner,_,ev,_⟩ := h.atSite
  have exit := prefer t (complete.active_exit hr.2.2 (he.started ev))
  have cut : Single (tape t) a.free := A.cuts (t := t) (p := a.free) (by omega) (by simp [sites])
  obtain ⟨_,atFree⟩ := A.lines.release
  obtain ⟨j,lt,pc,live⟩ := cut.passed (Nat.zero_le _) (List.getElem?_eq_some_iff.mp atFree).1 exit
  obtain ⟨w,last⟩ := A.freed he ha fresh delivery
    (c := c) ⟨t,j,_,home,owner,pc,List.getElem?_eq_getElem lt,.inl live⟩
  have mem : p ∈ a.sites := by rcases loc with rfl|rfl|rfl <;> simp [sites]
  obtain ⟨same,before⟩ := A.compare he ha h.atSite last.atSite mem
  by_cases eq : p = a.free
  · rw [same eq,last.value]
    decide
  have order := A.lines.order
  obtain ⟨ne,lt⟩ := before (by omega)
  exact (final w (ha.co_of_cause write last.writes
    ⟨.alloc c,hit,by rw [Exec.In,last.fp]; exact List.mem_singleton_self _⟩ ne lt)).elim

theorem Evidence.loaded_zero (size : a.columns = 512)
    (atI : (runs t)[i]? = some ⟨[[.acc ⟨span v t.1 b,.read .weak .ret val⟩]],[]⟩)
    (read : Loaded 4 val n) : n = 0 := by
  obtain ⟨e,ev⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨span v t.1 b,.read .weak .ret val⟩)
    atI rfl
  have mem : Loc.byte v (some (t.1,none)) b ∈ span v t.1 b := List.Mem.head _
  have rd : G.Reads e := by simp [Exec.Reads,Exec.acc?,ev,Op.reads]
  have touch := A.touch he mem (Exec.not_init_own ev) (.inl rd) (by rw [Exec.In,Exec.fp,ev]; exact mem)
  obtain ⟨y,h⟩ := touch.reader rd
  obtain ⟨w,o,stored,rfl⟩ := A.value he ha fresh delivery h
  obtain rfl := A.full_zero he ha size stored
  obtain ⟨_,_,_,_,_,atE⟩ := h
  cases ev.symm.trans atE
  exact read

end

end Lachesis.Flow.Barriers.GrantSlot
