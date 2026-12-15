import Proofs.Kit.Barriers.Trace.Blocks
import Proofs.Kit.Barriers.Trace.Paths
import Proofs.Kit.Barriers.Trace.Last

/-!
# From a control path to located accounts

There is no occurrence proof to be supplied after this point. Inverting
the local record of a contribution finds its seat, including asynchronous
signals in the presence of missing records. Placement at a physical
word still requires isolation from data and publication of its initial
value. These are independent of a phase number.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} [DecidableEq Q] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {win : Nat → Nat → Fin 32}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  (h : Blocks s d ℓ v finish) (ready : s.Evidence d g)

include h ready

/-- All facts linking the projection to the execution. The identities
of the events are fixed before any numbering of the phases. -/
theorem project (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (enough : Includes (runs := runs) G name limit)
    (keep : LocalWord → Bool) (code : Fin ℓ.nctas → EventList)
    (stop : ∀ t, limit t ≤ (runs t).length)
    (sizes : ∀ t, Credits ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp)
    (parts : ∀ t, let l := s.crew.memberAt (ℓ := ℓ) win t
                  let endAt := untilLive (tape t) (limit t)
                  (∃ ps, Segment (tape t) l.inp 0 endAt ps) ∧
                  Observed ((contacts (tape t) l.inp 0 endAt).filter (selected keep ∘ Prod.snd))
                    ((code t.1).flatMap
                      (s.crew.portion (wins (ℓ := ℓ) win t.1) (t.2.val/32) (t.2.val%32)))) :
    ∃ f : Report _ Loc, f.Valid runs name G ∧ f.limit = limit ∧
      (∀ t, f.atWord t = LocalWord.fp v t.1) ∧
      (∀ t ps, Segment (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp 0
        (untilLive (tape t) (limit t)) ps → f.raw t = ps) ∧
      (∀ t, f.marks t = contacts (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp 0
        (untilLive (tape t) (limit t))) ∧
      let use t := (f.marks t).filter (selected keep ∘ Prod.snd)
      let chart j := f.chart use name (h.thread j) (wins (ℓ := ℓ) win j)
      (∀ j, (chart j).Reads s.crew (code j) runs G) ∧
      ((∀ w, keep w) → ∀ a, G.mbUpdate a → ∃ j, (chart j).supplies s.crew a) ∧
      ∀ mode (tr : Fin ℓ.nctas → List (Stamp LocalWord Nat)), (∀ j, s.crew.Indexed (chart j).winner (code j) mode (tr j)) →
        (∀ j, ∀ x ∈ tr j, keep x.word) →
        let layout j := (chart j).layout s.crew (code j) G
        Located (fun j => (layout j).plan mode (tr j)) G (fun j => LocalWord.fp v j) keep := by
  obtain ⟨f,hf,endAt,words,raw,marks⟩ := ready.report (P := ℓ.prog d) (tape := tape) stop enough
    (fun _ => rfl) (h.addressed win)
    (fun t => (parts t).1) sizes
  let use t := (f.marks t).filter (selected keep ∘ Prod.snd)
  have sub : ∀ t, use t ⊆ f.marks t := fun _ => List.filter_sublist.subset
  let chart (j : Fin ℓ.nctas) := f.chart use name (h.thread j) (wins (ℓ := ℓ) win j)
  have reads (j) : (chart j).Reads s.crew (code j) runs G := by
    apply Report.reads hf inj hn B ha _ (h.unique j) sub
    · intro a i ha hi
      unfold use
      rw [marks]
      have obs := (parts (h.thread j a i)).2
      obtain ⟨ea,ei⟩ := h.coords j ha hi
      rw [ea,ei] at obs
      exact obs
    · intro a ha
      rw [h.widths a ha]
      exact (win j a).isLt
  have covered {a u} (hu : G.upd? a = some u) (hc : contribution u)
      (allKept : ∀ t w, G.fp a = f.atWord t w → keep w) : ∃ j, (chart j).supplies s.crew a :=
    Report.contributes hf inj hn h.thread (wins (ℓ := ℓ) win) h.cover hu hc
      (fun t _ w eq hm => List.mem_filter.mpr ⟨hm,allKept t w eq⟩)
  refine ⟨f,hf,endAt,fun t => by rw [words],raw,marks,reads,?_,?_⟩
  · intro allKept a ha
    rcases ha with ⟨_,_,hu⟩ | hu <;> exact covered hu trivial (fun _ w _ => allKept w)
  intro mode tr idx kept layout
  have location {j w a} (atWord : let p := (layout j).plan mode (tr j)
                                  p.Arr w a ∨ p.Wait w a) : G.fp a = LocalWord.fp v j w :=
    Report.location hf inj hn sub (reads j) (idx j) (fun _ _ _ _ => by rw [words]; rfl) atWord
  refine ⟨fun h => location h,?_,?_⟩
  · intro j w active
    rcases active with ⟨e,⟨_,_,x,hx,rfl,_⟩ | ⟨_,x,hx,rfl,_⟩⟩ <;> exact kept j _ hx
  · intro a u j w l hu hc hk ha hw
    have allKept (t) (z) (eq : G.fp a = f.atWord t z) : keep z := by
      rw [Exec.In,eq,words] at ha
      exact (LocalWord.apart hw ha).2 ▸ hk
    obtain ⟨i,hc⟩ := covered hu hc allKept
    obtain ⟨z,m,k,arr⟩ := Chart.covered (reads i) (idx i) hc
    have fp := location (j := i) (w := z) (a := a) (.inl ⟨m,k,arr⟩)
    rw [Exec.In,fp] at ha
    obtain ⟨eq,rfl⟩ := LocalWord.apart hw ha
    obtain rfl := Fin.ext eq
    exact ⟨m,k,arr⟩

end Lachesis.Flow.Barriers.Blocks

/-!
## Acquiring a common reply before agreeing on a path

A deterministic projection checked on all edges supplies one plan per
instance without assuming *any* original list of cuts. Its records
are the retained positions of the real tapes. The conclusion
is deliberately local to the selected words. It cannot discharge the
requirement to cover *all* updates for the phase-window judgment.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R]
  {s : Description Q} {g : Schedule Q LocalWord Nat} {d : KDecoded}
  {keep : Factor Q R} {a : Schedule R LocalWord Nat}

theorem Factor.Projects.retained (sub : keep.Projects g a) (ready : s.Evidence d g)
    {r : R} {l} (path : a.Path r l) {p} (hp : p ∈ l) : s.crew.fits p ∧ keep.keep p.word := by
  induction path with
  | stop => contradiction
  | more edge _ ih =>
    rcases List.mem_append.mp hp with here | later
    · obtain ⟨q,z,hz,eq⟩ := sub.inherits edge
      dsimp only at eq
      rw [eq] at here
      obtain ⟨mem,incl⟩ := List.mem_filter.mp here
      exact ⟨ready.participants q z hz p mem,incl⟩
    exact ih later

namespace Blocks

variable {ℓ : KLaunch} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {win : Nat → Nat → Fin 32}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}

def Selected (h : Blocks s d ℓ v finish) (a : Schedule R LocalWord Nat)
    (use : LocalWord → Bool) (win : Nat → Nat → Fin 32)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc)
    (limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc) (tr : Fin ℓ.nctas → Script a) : Prop :=
  (∀ t, Factor.Entered (s.crew.memberAt (ℓ := ℓ) win t) s.sketch.start a use (tape t)
    (untilLive (tape t) (limit t))) ∧
    f.Valid runs name G ∧ f.limit = limit ∧
    (∀ t, f.atWord t = LocalWord.fp v t.1) ∧
    (∀ t ps, Segment (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp 0
        (untilLive (tape t) (limit t)) ps → f.raw t = ps) ∧
    (∀ t, f.marks t = contacts (tape t) (s.crew.memberAt (ℓ := ℓ) win t).inp 0
      (untilLive (tape t) (limit t))) ∧
    let marks t := (f.marks t).filter (selected use ∘ Prod.snd)
    let chart j := f.chart marks name (h.thread j) (wins (ℓ := ℓ) win j)
    let code j := (tr j).trace.map Stamp.toPacket
    let layout j := (chart j).layout s.crew (code j) G
    (∀ j, (opening a).1 <+: code j ∧ (chart j).Reads s.crew (code j) runs G ∧
      s.crew.Indexed (chart j).winner (code j) a.mode (tr j).trace ∧
      (layout j).Accounts a.mode (tr j).trace G) ∧
    Located (fun j => (layout j).plan a.mode (tr j).trace) G (fun j => LocalWord.fp v j) use

theorem independent (h : Blocks s d ℓ v finish) (ready : s.Evidence d g)
    (free : keep.Free s d g a)
    (hr : (ℓ.prog d).Runs runs)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (enough : Includes (runs := runs) G name limit)
    (stop : ∀ t, limit t ≤ (runs t).length)
    (sizes : ∀ t, Credits ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp) :
    ∃ f tr, h.Selected a keep.keep win tape G name limit f tr := by
  have lane' : ∀ t, let l := s.crew.memberAt (ℓ := ℓ) win t
                    let endAt := untilLive (tape t) (limit t)
                    ∃ u, a.Path a.start u ∧ (opening a).1 <+: u ∧ Factor.Entered l s.sketch.start a keep.keep (tape t) endAt ∧
                      Observed ((contacts (tape t) l.inp 0 endAt).filter (selected keep.keep ∘ Prod.snd))
                        (Exec.Protocol.project u l.role l.seats) := by
    intro t
    obtain ⟨ha,hi⟩ := h.bounds t
    obtain ⟨elected,_,window,_,start,_⟩ := h.entry win t
    have live := untilLive.live (tape t) (stop t)
    apply free.stream (s.crew.member ha hi _) rfl live window start
    intro p bc k guard i z lt hc hs active
    exact reply bc h.aligned hr.2.1 el elected (h.addressed win t).rank
      (lt.trans_le live.1) (live.earlier lt).2 hc hs active
  let : Nonempty (Fin ℓ.nthreads) := ⟨⟨0,h.positive⟩⟩
  choose word path head seg obs using lane'
  have sub := free.toProjects
  choose code paths parts using fun j : Fin ℓ.nctas =>
    sub.common (fun i : Fin ℓ.nthreads => word (j,i)) (fun i => path (j,i))
  have valid : ∀ w, (a.mode w).Valid := sub.mode.symm ▸ ready.valid
  obtain ⟨_,ok⟩ := sub.valid
  obtain ⟨tr,label⟩ := a.scripts valid ok paths
  obtain ⟨f,hf,bound,placed,raw,marks,reads,_,loc⟩ :=
    h.project (tape := tape) ready B ha inj hn enough keep.keep
      (fun j => (tr j).trace.map Stamp.toPacket) stop sizes (fun t => by
        refine ⟨⟨_,(seg t).choose_spec.1⟩,?_⟩
        rw [label]
        obtain ⟨rest,eq⟩ := parts t.1 t.2
        rw [← eq,List.flatMap_append,Crew.flat]
        exact ⟨(obs t).agrees.trans ⟨_,rfl⟩,(obs t).ordered,(obs t).paired⟩)
  let use t := (f.marks t).filter (selected keep.keep ∘ Prod.snd)
  let chart (j : Fin ℓ.nctas) := f.chart use name (h.thread j) (wins (ℓ := ℓ) win j)
  have retained (j) (x) (hx : x ∈ (tr j).trace) :=
    sub.retained ready (tr j).path (List.mem_map_of_mem hx)
  have idx j : s.crew.Indexed (chart j).winner ((tr j).trace.map Stamp.toPacket) a.mode (tr j).trace :=
    ⟨(tr j).checked,rfl,ready.groups,fun x hx => (retained j x hx).1,(reads j).winner⟩
  have begins j : (opening a).1 <+: (tr j).trace.map Stamp.toPacket := by
    rw [label]
    exact (head (j,⟨0,h.positive⟩)).trans (parts j _)
  exact ⟨f,tr,seg,hf,bound,placed,raw,marks,fun j =>
    ⟨begins j,reads j,idx j,Chart.accounts (reads j) (idx j) B.events valid⟩,
    loc _ _ idx (fun j x hx => (retained j x hx).2)⟩

end Blocks

end Lachesis.Flow.Barriers

/-! ## Detect single-role transaction words on a projected stream -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

def sendsFrom {R : Type} (a : Schedule R LocalWord Nat) (w : LocalWord)
    (role : Nat) (q : R) : Bool :=
  (a.out q).all fun e => e.1.all fun p =>
    p.word != w || (p.action matches .wait _) || p.role == role

theorem Factor.Projects.only {Q R : Type} [DecidableEq Q] [DecidableEq R]
    {a : Schedule R LocalWord Nat} {g : Schedule Q LocalWord Nat}
    {f : Factor Q R} (sub : f.Projects g a)
    {w : LocalWord} (kept : f.keep w) {role : Nat} (one : ∀ q, sendsFrom a w role q)
    {xs : EventList} (path : g.Path g.start xs) {p : Packet LocalWord Nat}
    (mem : p ∈ xs) (word : p.word = w) {n u} (act : p.action = .send n u) :
    OneRole xs p := by
  obtain ⟨ys,small,pre⟩ := sub.path path
  have atRole {q zs} (edge : a.Path q zs) {z} (hz : z ∈ zs)
      (hw : z.word = w) {m v} (ha : z.action = .send m v) : z.role = role := by
    induction edge with
    | stop => contradiction
    | @more q x _ _ next _ ih =>
      rcases List.mem_append.mp hz with here | later
      · have ok := one q
        simp only [sendsFrom,List.all_eq_true] at ok
        simpa [hw,ha] using ok _ next _ here
      exact ih later
  have lifted {x} (hx : x ∈ xs) (hw : x.word = w) : x ∈ ys :=
    pre.subset (List.mem_filter.mpr ⟨hx,hw.symm ▸ kept⟩)
  intro y hy same j v hit
  exact (atRole small (lifted hy (same.trans word)) (same.trans word) hit).trans
    (atRole small (lifted mem word) word act).symm

end Lachesis.Flow.Barriers
