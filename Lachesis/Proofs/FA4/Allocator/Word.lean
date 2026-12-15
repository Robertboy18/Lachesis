import Proofs.FA4.Allocator.Release

/-! # The coherence history of an FA4 allocator

Each read-modify-write reads its program-order predecessor. A complete
run therefore ends with the whole allocator free, its permit surrendered.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c k k' u : Nat} {a w : E} {p p' : Point}
  {x x' : Access Loc Empty .thread} {v : Val}

/-- One 16-unit allocation at base zero. Surrender changes only the bound on the next request. -/
def held (cap : Nat) : TmemState := ⟨TmemState.init.sizes.set 0 16,cap⟩

theorem Here.read_prev (ha : Here f G t p k a x) (H : Context d f G) (hw : Here f G t p' k' w x')
    (hp : p' < p) (hx : x.op.reads) (hxw : x.op.writes) (hw' : x'.op.writes) (he : x'.fp = x.fp)
    (hv : ((G.wv w).obj = true ∧ G.fp a ≠ []) ∨
      ∃ m k, G.wv w = .num m ∧ (∀ l ∈ G.fp a, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp a).length))
    (others : ∀ {y l}, G.Writes y → ¬G.IsInit y → G.In y l → G.In a l → y ≠ a → y ≠ w →
      G.Cause y w ∨ G.Cause a y) : G.rv a = G.wv w := by
  obtain ⟨hne,hc⟩ := hw.before H ha hp
  exact H.admitted.read_last (ha.rd hx) ha.ni (Exec.not_nc_writes (ha.wr hxw))
    (hw.wr hw') hw.ni (hw.fp.trans (he.trans ha.fp.symm)) hv hne hc others

theorem Update.modifies (ha : Update f G c a) : G.Writes a ∧ G.Reads a ∧ G.obj a := by
  cases ha with
  | take _ _ he | give _ he | free _ _ he =>
    refine ⟨he.wr rfl,he.rd rfl,?_⟩
    obtain ⟨_,_,he⟩ := he
    simp [Exec.obj,Exec.acc?,he,Op.obj,Upd.obj]

theorem Update.atomic (ha : Update f G c a) (hw : Update f G c w) : G.AtomicWith a w :=
  .inr ⟨ha.modifies.2.2,hw.modifies.2.2,by simp [Exec.SameFp,Exec.In,ha.fp,hw.fp]⟩

namespace Context

variable (H : Context d f G)
include H

theorem give_value (ht : Lead c t)
    (ha : Here f G t (drain ℓ c 1106) 2 a ⟨[.alloc c],.rmw .weak .relinquish none v⟩) :
    v = .tmem (held 16) := by
  obtain ⟨w,_,_,_,hw,_,_⟩ := H.grant ht
    (prior_reached (H.trace.prior ht.warp).1 (ha.position H.events.upTo).reached entry_lt_drain)
  have hval : G.wv w = .tmem (held 16) := by
    obtain ⟨_,_,he⟩ := hw
    simp [Exec.wv,Exec.acc?,he,Upd.eval,held,TmemState.init,allocUnits,tmemCols,unitCols]
  have hr : G.rv a = G.wv w := by
    apply ha.read_prev H hw entry_lt_drain rfl rfl rfl rfl (.inl ⟨by rw [hval]; rfl,by rw [ha.fp]; simp⟩)
    intro y l _ hi hy hl hne hnw
    simp only [Exec.In,ha.fp,List.mem_singleton] at hl
    subst l
    cases H.update hi hy with
    | take ht' _ he =>
      cases ht.unique ht'
      exact (hnw (H.same_take ht (.inl rfl) (he.position H.events.upTo) (hw.position H.events.upTo))).elim
    | give ht' he =>
      cases ht.unique ht'
      exact (hne (H.same_give ht (he.position H.events.upTo) (ha.position H.events.upTo))).elim
    | free ht' _ he =>
      cases ht.unique ht'
      exact .inr (ha.before H he give_lt_free).2
  obtain ⟨_,_,he⟩ := ha
  simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr.trans hval

theorem free_value (ht : Lead c t)
    (ha : Here f G t (drain ℓ c 1110) 2 a ⟨[.alloc c],.rmw .weak (.dealloc u 16) none v⟩) :
    v = .tmem (held 0) := by
  have hpr := (H.trace.prior ht.warp).2.1
  rw [ht.1] at hpr
  obtain ⟨w,v',hw⟩ := H.surrender ht
    (prior_reached hpr (ha.position H.events.upTo).reached give_lt_free)
  have hval : G.wv w = .tmem (held 0) := by
    obtain rfl := H.give_value ht hw
    obtain ⟨_,_,he⟩ := hw
    simp [Exec.wv,Exec.acc?,he,Upd.eval,held]
  have hr : G.rv a = G.wv w := by
    apply ha.read_prev H hw give_lt_free rfl rfl rfl rfl (.inl ⟨by rw [hval]; rfl,by rw [ha.fp]; simp⟩)
    intro y l _ hi hy hl hne hnw
    have hov : G.Overlap y a := ⟨l,hy,hl⟩
    simp only [Exec.In,ha.fp,List.mem_singleton] at hl
    subst l
    cases H.update hi hy with
    | take ht' _ he =>
      cases ht.unique ht'
      exact .inl (he.before H hw entry_lt_drain).2
    | give ht' he =>
      cases ht.unique ht'
      exact (hnw (H.same_give ht (he.position H.events.upTo) (hw.position H.events.upTo))).elim
    | free ht' _ he =>
      cases ht.unique ht'
      exact (hne (H.same_free ht (he.position H.events.upTo) (ha.position H.events.upTo) hov)).elim
  obtain ⟨_,_,he⟩ := ha
  simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr.trans hval

theorem word_defined (ha : Update f G c a) : ∀ x ∈ G.acc? a, x.2.defined := by
  cases ha with
  | take ht hv he =>
    obtain ⟨rfl,rfl⟩ := H.first ht hv he
    obtain ⟨_,_,he⟩ := he
    simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq,forall_eq']
    simp [Op.mapR,Op.defined,Upd.eval,TmemState.init,Cond.eval,allocUnits,tmemCols,unitCols]
  | give ht he =>
    obtain rfl := H.give_value ht he
    obtain ⟨_,_,he⟩ := he
    simp [Exec.acc?,he,Op.defined,Upd.eval]
  | free ht hu he =>
    obtain rfl := H.zero hu
    obtain rfl := H.free_value ht he
    obtain ⟨_,_,he⟩ := he
    simp [Exec.acc?,he,Op.defined,Upd.eval,TmemState.holds,held,TmemState.init,allocUnits,tmemCols,unitCols]

theorem word_last (hc : (ℓ.prog d).Complete runs) (hn : ∀ t, ((ℓ.prog d).env t).NoCancel)
    (ha : Update f G c a) (hl : ∀ w, ¬G.co a w) : (G.wv a).owed = false := by
  have last {t : Thread ℓ} {p k x} (ht : Lead c t) (he : Here f G t p k a x)
      (hp : p < drain ℓ c 1110) : False := by
    obtain ⟨i,r,v,w,hr,hp',hf⟩ := H.free_stage ht (.inr (hc.run (hc.not_cancels hn) t))
    obtain ⟨z,hz⟩ := H.events.own_of (k := 2) (j := 0)
      (x := .acc ⟨[.alloc c],.rmw .weak (.dealloc 0 16) none v⟩) hr (by rw [hf]; rfl)
    have hx : Here f G t (drain ℓ c 1110) 2 z ⟨[.alloc c],.rmw .weak (.dealloc 0 16) none v⟩ :=
      ⟨i,hp',hz⟩
    obtain ⟨hne,hc'⟩ := he.before H hx hp
    exact hl z (H.admitted.co_of_cause ha.modifies.1 (hx.wr rfl)
      ⟨.alloc c,by simp [Exec.In,ha.fp], by simp [Exec.In,hx.fp]⟩ hne hc')
  cases ha with
  | take ht _ he => exact (last ht he entry_lt_drain).elim
  | give ht he => exact (last ht he give_lt_free).elim
  | free ht hu he =>
    obtain rfl := H.zero hu
    obtain rfl := H.free_value ht he
    obtain ⟨_,_,he⟩ := he
    have hw : G.wv a = .tmem {TmemState.init with cap := 0} := by
      simp [Exec.wv,Exec.acc?,he,Upd.eval,TmemState.holds,held,TmemState.init,allocUnits,tmemCols,unitCols]
    rw [hw]
    decide

end Context
end Lachesis.FA4.Allocator
