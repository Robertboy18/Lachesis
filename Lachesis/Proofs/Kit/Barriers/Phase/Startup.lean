import Proofs.Kit.Barriers.Access.Named

/-!
# Publishing the first initialization

A word used first by each role needs no return paths
through those words. Even with several phases, any indirect path to
a later post of that word would have to return through the very next
phase. Its supply rank excludes this. Hence the earlier wait provided
by reuse is on the same role.
-/

namespace Lachesis.Exec.Protocol

variable {Q W A : Type} {g : Schedule Q W A} {w : W}

namespace Schedule

variable [DecidableEq Q] [DecidableEq W] [DecidableEq A]

/-- A sufficient finite test. A graph whose entry is revisited can
instead give the list property itself. -/
def starts (g : Schedule Q W A) (states : List Q) (w : W) : Bool :=
  decide (g.start ∈ states) && states.all fun q =>
    (g.out q).all fun e => decide (e.2 ∈ states ∧ e.2 ≠ g.start) &&
      if q = g.start then decide (e.1.Pairwise fun x y => x.role = y.role → y.word = w → x.word = w)
      else e.1.all (fun x => x.word != w)

theorem starts_ok {states : List Q} (ok : g.starts states w) {l} (h : g.Path g.start l) :
    l.Pairwise fun x y => x.role = y.role → y.word = w → x.word = w := by
  simp only [starts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  suffices ∀ {q u}, g.Path q u → q ∈ states →
      (u.Pairwise fun x y => x.role = y.role → y.word = w → x.word = w) ∧ (q ≠ g.start → ∀ x ∈ u, x.word ≠ w) from
    (this h ok.1).1
  intro q u path
  induction path with
  | stop => simp
  | @more q l r xs edge rest ih =>
    intro mem
    obtain ⟨⟨hr,ne⟩,first⟩ := ok.2 q mem _ edge
    obtain ⟨tail,absent⟩ := ih hr
    have none := absent ne
    have next : q ≠ g.start → ∀ x ∈ l, x.word ≠ w := by
      intro neq
      simpa [neq] using first
    refine ⟨List.pairwise_append.mpr ⟨?_,tail,fun _ _ y hy _ hw => (none _ hy hw).elim⟩,?_⟩
    · by_cases eq : q = g.start
      · simpa only [ite_eq_left eq,decide_eq_true_eq] using first
      exact List.pairwise_iff_getElem.mpr (fun _ _ _ hj _ _ hw => (next eq _ (List.getElem_mem hj) hw).elim)
    intro neq x hx
    exact (List.mem_append.mp hx).elim (next neq x) (none x)

end Schedule

namespace Stamp.Checked

variable {T : List (Stamp W A)} {m : W → Mode} {x y q : Stamp W A} (C : Stamp.Checked m T)

include C

theorem earlier (hy : y ∈ T) (hw : 0 < y.width) (hx : x ∈ T) (wait : x.waits)
    (same : y.word = x.word) (lt : y.phase < x.phase) : y.rank < x.rank := by
  have pos := covers.left hw
  have bound := C.bounds hy pos
  rw [same] at bound
  obtain ⟨p,hp,he,hm,hs,hr⟩ := C.supply hx wait lt bound
  rw [C.owner hp hy hs pos (he.trans same.symm) hm] at hr
  exact hr

theorem behind (path : Depends T q x) : q.waits ∧ q.rank < x.rank := by
  induction path with
  | direct hp => exact ⟨hp.waits,hp.before⟩
  | via hr hp hy hw he hm _ ih =>
    exact ⟨ih.1,lt_trans ih.2 ((C.earlier hy hw hr hp.waits he hm).trans hp.before)⟩

theorem again (front : (T.map Stamp.toPacket).Pairwise fun x y => x.role = y.role → y.word = w → x.word = w)
    (x : Stamp W A) (hx : x ∈ T) (he : x.word = w) (hw : 0 < x.width) (hp : 0 < x.phase) :
    ∃ q ∈ T, q.word = w ∧ q.phase = x.phase ∧ q.Prior x := by
  obtain ⟨q,hq,hq',ph,path⟩ := C.reuse hx hw hp
  refine ⟨q,hq,hq'.trans he,ph,?_⟩
  cases path with
  | direct prior => exact prior
  | @via _ y r hr prior hy hw' same lt path =>
    have er : r.word = x.word := by
      obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hr
      obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hx
      have lt := prior.before
      rw [← ei,← ej,C.index (List.getElem?_eq_getElem hi),C.index (List.getElem?_eq_getElem hj)] at lt
      have first := List.pairwise_iff_getElem.mp (List.pairwise_map.mp front) i j hi hj lt
      rw [ei,ej] at first
      exact (first prior.role he).trans he.symm
    have top : r.phase ≤ x.phase := le_of_not_gt fun gt =>
      (not_lt_of_ge prior.before.le) (C.earlier hx hw hr prior.waits er.symm gt)
    obtain ⟨wait,before⟩ := C.behind path
    exact (not_lt_of_ge before.le
      (C.earlier hy hw' hq wait (same.trans (er.trans hq'.symm)) (by omega))).elim

end Stamp.Checked

open Front

/-- Before proving that *any* mbarrier is live, each observed
acquire at the entry already synchronizes with every earlier seat. -/
theorem Located.early [DecidableEq Q] [DecidableEq A] {ℓ : KLaunch} {d : KDecoded} {E : Type}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (B : Prefix (ℓ.prog d) runs G) (hr : (ℓ.prog d).Runs runs) (unpaired : d.paired = false) (good : G.Admitted)
    {g : Schedule Q LocalWord A} {tr : Fin ℓ.nctas → Script g}
    {f : Fin ℓ.nctas → Layout LocalWord A E} {keep : LocalWord → Bool} {v : String}
    (h : Located (fun j => (f j).plan g.mode (tr j).trace) G (fun j => LocalWord.fp v j) keep)
    {j : Fin ℓ.nctas} (acc : (f j).Accounts g.mode (tr j).trace G)
    {b : BarId} (kind : (g.mode (.bar b.val)).named)
    {states} (first : g.starts states (.bar b.val)) :
    let p := (f j).plan g.mode (tr j).trace
    ∀ {m a}, p.wait (.bar b.val) m a → p.Reached G (.bar b.val) m a := by
  let w := LocalWord.bar b.val
  have check := (tr j).checked
  have isolated := g.starts_ok first (tr j).path
  have rules := acc.rendezvous check w kind
    (fun active => h.bar B hr unpaired (j := j) (b := b) (h.retained active) kind (acc.arrives check))
    (check.again isolated)
  intro p m a waited
  exact ((rules.good good a).wait (w := ()) waited).reached

end Lachesis.Exec.Protocol

/-!
## Word addresses on every path

Check the named id range and the set of shared offsets once, on the same
rows used for the opening check. The application only has to separate
the listed bytes from its data.
-/

namespace Lachesis.Exec.Protocol

def LocalWord.listed (mode : LocalWord → Mode) (offsets : List Nat) : LocalWord → Bool
  | .bar b => decide (b < 16) && (mode (.bar b)).named
  | .mb b => decide (b ∈ offsets)

namespace Schedule
variable {R A : Type} [DecidableEq R] {a : Schedule R LocalWord A} {states : List R}
  {w : LocalWord} {offsets : List Nat}

def addresses (a : Schedule R LocalWord A) (states : List R) (offsets : List Nat) : Bool :=
  states.all fun q => (a.out q).all fun z => z.1.all fun p => p.word.listed a.mode offsets

variable [DecidableEq A]

theorem addresses_ok (early : a.starts states w) (ok : a.addresses states offsets)
    {xs} (path : a.Path a.start xs) : ∀ p ∈ xs, p.word.listed a.mode offsets := by
  simp only [starts,addresses,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at early ok
  suffices ∀ q ys, q ∈ states → a.Path q ys → ∀ p ∈ ys, p.word.listed a.mode offsets from
    this _ _ early.1 path
  intro q ys hq walk
  induction walk with
  | stop => simp
  | more edge _ ih =>
    intro p hp
    exact (List.mem_append.mp hp).elim (ok _ hq _ edge p) (ih (early.2 _ hq _ edge).1.1 p)

end Schedule

end Lachesis.Exec.Protocol
