import Tests.PairRoom.Fit

/-!
# Returning from a cluster barrier

Every arrival has its own thread. A returned wait needs four
arrivals, so all threads arrived. The second barrier puts the two
grants before the frees and the new request. The third cannot
return until the request has succeeded.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

variable {t : Fin 4} {i k j : Nat} {r : StepOut Loc} {x : Ev Loc}
  {runs : Fin 4 → List (StepOut Loc)} {E : Type} {G : Exec (ids (Fin 4) Nat Nat Loc) E}

theorem at_position (at_ : (runs t)[i]? = some r) :
    (0,k,j,x) ∈ watched r ↔ ownAt runs t i k j = some x ∧ watch x := by
  rw [watched,List.mem_filter]
  constructor
  · rintro ⟨hm,hx⟩
    have he := ownAt_of_mem (runs := fun _ : Unit => [r]) (t := ()) hm
    exact ⟨by simpa [ownAt,at_] using he,hx⟩
  · rintro ⟨he,hx⟩
    exact ⟨ownAt_mem (runs := fun _ : Unit => [r]) (t := ()) (by simpa [ownAt,at_] using he),hx⟩

theorem recorded (hr : test.core.Runs runs) (he : ownAt runs t i k j = some x) (hw : watch x) :
    ∃ l r, (test.script t)[i]? = some l ∧ Events t ((before test t i).clu/2) r l ∧
      (0,k,j,x) ∈ watched r := by
  obtain ⟨r,at_,_⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hs⟩ := hr.1 t
  obtain ⟨tape,_⟩ := Flow.of_run hs
  have lt := (prefix_pc hr tape (List.getElem?_eq_some_iff.mp at_).1).1
  have line := List.getElem?_eq_getElem lt
  exact ⟨_,r,line,events hr at_ line,(at_position at_).2 ⟨he,hw⟩⟩

/-- All threads have reached the third barrier, or the end of the
short script. In particular the third grant has finished. -/
def Issued (runs : Fin 4 → List (StepOut Loc)) := ∀ t, third t ≤ (runs t).length

theorem reach (hr : test.core.Runs runs) (hc : Issued runs) {l}
    (line : (test.script t)[i]? = some l) (hi : i < third t) :
    ∃ r, (runs t)[i]? = some r ∧ Events t ((before test t i).clu/2) r l := by
  have at_ := List.getElem?_eq_getElem (hi.trans_le (hc t))
  exact ⟨_,at_,events hr at_ line⟩

theorem no_unit (hr : test.core.Runs runs) (t : Fin 4) (i : Nat) (r : StepOut Loc) (at_ : (runs t)[i]? = some r) :
    r.unit = [] := by
  obtain ⟨_,hs⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run hs
  exact (clean_record (x.step at_)).1

/-- Record of the second arrival. -/
def second (t : Fin 4) : Nat := if t.val % 2 = 0 then 4 else 2

private theorem second_round (test : Sample) (t : Fin 4) :
    (test.script t)[second t]? = some .arrive ∧ (before test t (second t)).clu / 2 = 1 ∧
    (test.script t)[second t + 1]? = some .wait ∧ (before test t (second t + 1)).clu / 2 = 1 := by
  obtain ⟨a,w⟩ := (show ∀ t : Fin 4, (test.script t)[second t]? = some .arrive ∧
    (test.script t)[second t + 1]? = some .wait by cases test <;> native_decide) t
  refine ⟨a,?_,w,?_⟩
  · rw [(at_line a).2.1]; unfold second; split <;> decide
  · rw [(at_line w).2.1]; unfold second; split <;> decide

private def index (t : Fin 4) (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then second t else third t

private theorem arriving {t i} (line : (test.script t)[i]? = some .arrive) :
    i = index t ((before test t i).clu / 2) := by
  have check : ∀ u : Fin 4, ∀ j : Fin 10, (test.script u)[j.val]? = some .arrive →
      j.val = index u ((before test u j.val).clu / 2) := by cases test <;> native_decide
  have bound := (show ∀ t : Fin 4, (test.script t).length ≤ 10 by cases test <;> native_decide) t
  exact check t ⟨i,(List.getElem?_eq_some_iff.mp line).1.trans_le bound⟩ line

private theorem round_event (hr : test.core.Runs runs) {n : Nat} {fp op}
    (he : ownAt runs t i k j = some (.acc ⟨fp,op⟩)) (hit : Loc.cround 0 n ∈ fp) :
    k = 2 ∧ j = 0 ∧
    ((i = index t n ∧ ∃ v, Ev.acc ⟨fp,op⟩ = arrives n v) ∨ ∃ v, Ev.acc ⟨fp,op⟩ = waits n v) := by
  obtain ⟨l,r,line,es,mem⟩ := recorded hr he (List.any_eq_true.mpr ⟨_,hit,rfl⟩)
  cases l with
  | arrive =>
    obtain ⟨v,h⟩ := es
    simp only [h,List.mem_singleton,Prod.mk.injEq,arrives,Ev.acc.injEq,Access.mk.injEq] at mem
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := mem
    simp only [List.mem_singleton,Loc.cround.injEq] at hit
    rw [hit.2]
    exact ⟨rfl,rfl,.inl ⟨arriving line,_,rfl⟩⟩
  | wait =>
    obtain ⟨v,h⟩ := es
    simp only [h,List.mem_singleton,Prod.mk.injEq,waits,Ev.acc.injEq,Access.mk.injEq] at mem
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := mem
    simp only [List.mem_singleton,Loc.cround.injEq] at hit
    exact ⟨rfl,rfl,.inr ⟨v,by rw [hit.2]; rfl⟩⟩
  | alloc =>
    rw [Events] at es
    split at es
    · obtain ⟨_,_,_,_,_,h⟩ := es
      simp [h,grant] at mem
      rcases mem with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> simp at hit
    · simp [es] at mem
  | free =>
    obtain ⟨_,h⟩ := es
    simp [h,free] at mem
    obtain ⟨_,_,rfl,_⟩ := mem
    simp at hit
  | exit => simp [show watched r = [] from es] at mem

private theorem counted (n : Nat) (hr : test.core.Runs runs) (hx : test.core.Executes runs G) :
    G.Counted (.cround 0 n) := by
  constructor
  · rintro w ⟨l,v,he⟩ hl
    simp [Exec.In,Exec.fp,he] at hl
    subst l
    have h := hx.initial_value he
    rw [Exec.wv,he,h]; rfl
  · intro e hit ni
    obtain ⟨name,_,_,hn,_⟩ := hx
    rcases Prog.name_cases hn (no_unit hr) e with
      ⟨_,_,he⟩ | ⟨t,i,k,j,y,_,at_,he⟩
    · exact (ni ⟨_,_,he⟩).elim
    cases y with
    | acc a =>
      obtain ⟨_,_,h⟩ := round_event hr at_ (by simpa [Exec.In,Exec.fp,Ev.fp,he] using hit)
      rcases h with ⟨_,v,h⟩ | ⟨v,h⟩
      · rw [h] at he
        exact .inl ⟨_,_,_,_,_,he⟩
      · rw [h] at he
        exact .inr (.inr ⟨_,_,_,_,_,_,he⟩)
    | meet m o ins =>
      simp [Exec.In,Exec.fp,Ev.fp,he] at hit
      subst m
      exact .inr (.inl ⟨_,_,_,_,_,he⟩)
    | _ => simp [Exec.In,Exec.fp,Ev.fp,he] at hit

/-- Each round sees at most one arrival per thread. Returning requires
four distinct arrivals, so each thread contributed. -/
private theorem returned (hr : test.core.Runs runs) (hx : test.core.Executes runs G) (ha : G.Admitted)
    {w : E} {n v} (wait : G.ev w = .own t (t,i) 2 (waits n v)) (u : Fin 4) :
    ∃ a x, G.ev a = .own u (u,index u n) 2 (arrives n x) ∧
      index u n < (runs u).length ∧ G.Sync a w := by
  classical
  have hc := counted n hr hx
  let A := (Exec.Counted.finite hx.upTo (.cround 0 n)).toFinset
  have cover (a : E) : a ∈ A ↔ G.Arrival (.cround 0 n) a := by simp [A]
  have lower : 4 ≤ A.card := by
    obtain ⟨z,hz,_,full⟩ := hc.source ha cover (by decide) wait
    have lt : (A.filter (G.co · z)).card < A.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,fun sub => ?_⟩
      exact ha.wf.co_irrefl z (Finset.mem_filter.mp (sub hz)).2
    omega
  obtain ⟨name,inj,_,hn,_,cta,clu,_⟩ := hx
  let who (a : E) : Fin 4 := (G.thOf a).getD 0
  have at_site (a) (mem : a ∈ A) :
      name a = .own (who a) (index (who a) n) 2 0 ∧
      index (who a) n < (runs (who a)).length ∧
      ∃ x, G.ev a = .own (who a) (who a,index (who a) n) 2 (arrives n x) := by
    obtain ⟨u,q,k,s,x,e⟩ := (cover _).mp mem
    have th : who a = u := by simp [who,Exec.thOf,e]
    rw [th]
    obtain ⟨j,b,rfl,nm,pos⟩ := Prog.own_name hn e
    obtain ⟨rfl,rfl,al⟩ := round_event hr pos (List.mem_singleton_self _)
    rcases al with ⟨rfl,_,eq⟩ | ⟨_,eq⟩
    · obtain ⟨_,at_,_⟩ := Option.bind_eq_some_iff.mp pos
      cases eq
      exact ⟨nm,(List.getElem?_eq_some_iff.mp at_).1,_,e⟩
    · cases eq
  have image : (A.image who).card = A.card := by
    apply Finset.card_image_iff.mpr
    intro a h b g he
    exact inj (by rw [(at_site a h).1,(at_site b g).1,he])
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (A.image who))
    (by simpa [image] using lower)
  have card : A.card ≤ 4 := by rw [← image,eq]; simp
  obtain ⟨a,mem,rfl⟩ := Finset.mem_image.mp (eq.symm ▸ Finset.mem_univ u : u ∈ A.image who)
  obtain ⟨_,lt,x,arr⟩ := at_site a mem
  refine ⟨a,x,arr,lt,cluster_barrier_sync ha hc cover card wait arr ?_⟩
  have place : ∀ u : Fin 4, test.core.clu (test.core.cta u) = 0 := by cases test <;> native_decide
  simp [Exec.cluOf,Exec.ctaOf,Exec.thOf,arr,wait,cta,clu,place]

private theorem wait_event (hr : test.core.Runs runs) (hx : test.core.Executes runs G)
    (line : (test.script t)[i]? = some .wait) {n} (round : (before test t i).clu / 2 = n)
    (lt : i < (runs t).length) : ∃ w v, G.ev w = .own t (t,i) 2 (waits n v) := by
  have at_ := List.getElem?_eq_getElem lt
  have es := events hr at_ line
  rw [round] at es
  obtain ⟨v,h⟩ := es
  have hit := ((at_position at_).mp (by rw [h]; exact List.mem_singleton_self _ :
    (0,2,0,waits n v) ∈ watched _)).1
  obtain ⟨name,_,cov,hn,_⟩ := hx
  obtain ⟨w,hw⟩ := cov (.own t i 2 0) (by simp [Prog.evAt,hit])
  exact ⟨w,v,Prog.ev_own hn hw hit⟩

variable {rk : E → Nat}

/-- Neither free nor the third request can come before the second grant. -/
theorem through_barrier (hr : test.core.Runs runs) (hc : Issued runs) (hx : test.core.Executes runs G)
    (hs : Gen.Seq G rk) {b e : E} {k' : Nat} {y}
    (hb : G.ev b = .own 0 (0,3) k x) (he : G.ev e = .own t (t,i) k' y)
    (late : second t + 1 < i) : rk b < rk e := by
  have ha := Gen.admitted hx hs
  have ranked := hs.ranked fun _ l _ _ _ => let ⟨a,h⟩ := Gen.inits hx l; ⟨a,Gen.of_init h⟩
  obtain ⟨_,_,l,m⟩ := second_round test t
  have lt : second t + 1 < third t := by unfold second third; split <;> decide
  obtain ⟨w,_,wait⟩ := wait_event hr hx l m (lt.trans_le (hc t))
  obtain ⟨a,_,arr,_,sync⟩ := returned hr hx ha wait 0
  obtain ⟨_,_,_,_,ro,_⟩ := hx
  exact (hs.po _ _ (Prog.po_own ro hb arr (.inl (by decide)))).trans
    ((ranked.sync sync).trans (hs.po _ _ (Prog.po_own ro wait he (.inl late))))

theorem issued_of_wait (hr : (core .barrier).Runs runs) (hx : (core .barrier).Executes runs G)
    (ha : G.Admitted) (lt : third t + 1 < (runs t).length) : Issued runs := by
  have line := (show ∀ u, (script .barrier u)[third u + 1]? = some .wait by native_decide) t
  have round : (before .barrier t (third t + 1)).clu / 2 = 2 := by
    rw [(at_line line).2.1]; unfold third; split <;> decide
  obtain ⟨_,_,wait⟩ := wait_event hr hx line round lt
  exact fun u => let ⟨_,_,_,lt,_⟩ := returned hr hx ha wait u; lt.le

end Lachesis.PairRoom.Sample
