import Proofs.Exist.Base
import Proofs.Exist.Occupancy

/-!
# Words that matter at a stop

Units, cells, the output of a grant and the hand-over byte have
different roles. In particular, a leader may take the units, mark the
cells and write its destination before it waits for the other CTA.
While assembling one joint stop, further grants can only take away
possible bases. Other warps can keep waiting on the new free sets.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq R]
  {P : Prog Th Cta Clu L R}

def Cell (P : Prog Th Cta Clu L R) (l : L) := P.space l = .tmem

/-- Poll attempts may use these bytes while the meeting groups stop. -/
def Byte (P : Prog Th Cta Clu L R) (l : L) :=
  P.space l ≠ .res ∧ ¬Cell P l ∧ ¬Hand P l

def Stable (P : Prog Th Cta Clu L R) (l : L) := Round P l ∨ Hand P l

def Mutable (P : Prog Th Cta Clu L R) (l : L) :=
  Cell P l ∨ Allocator P l ∨ Output P l

/-- A grant that waits to hand over its base can change cells and
allocators. Its only other store leaves a number at the destination. -/
def MayWrite (P : Prog Th Cta Clu L R) (N : Mem L) (l : L) :=
  Cell P l ∨ Allocator P l ∨ Output P l ∧ (N l).2.obj = false

theorem MayWrite.mutable {N : Mem L} {l : L} (h : MayWrite P N l) : Mutable P l :=
  h.imp_right (fun x => x.imp_right And.left)

namespace Fit

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

variable (fit : Fit P)

include fit

theorem alloc {l} (h : Allocator P l) : P.space l = .res := fit.words.2.2 _ (.inl h)

theorem round {l} (h : Round P l) : P.space l = .res := fit.words.2.2 _ (.inr h)

theorem hand {l} (h : Hand P l) : P.space l = .shared := by
  obtain ⟨t,p,hp,rfl⟩ := h
  exact (fit.pairs t p hp).1

theorem found {t w n l} (h : (P.env t).locate w 1 n = some l) : ¬Hand P l := by
  rintro ⟨u,p,hp,rfl⟩
  exact (fit.pairs u p hp).2 t w n h

theorem bytes {t w a k n ls} (h : (P.env t).bytes w a k n = some ls) :
    ls.length = k ∧ ∀ l ∈ ls, P.space l ≠ .res ∧ ¬Hand P l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  refine ⟨(Front.mapM_getElem? h).1.trans List.length_range,?_⟩
  intro l hl
  obtain ⟨i,_,hi⟩ := Front.mapM_mem h _ hl
  exact ⟨(fit.locate _ _ _ _ hi).1,fit.found hi⟩

theorem output {l} (h : Output P l) : P.space l ≠ .res ∧ ¬Hand P l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,hl⟩ := h
  exact (fit.bytes hb).2 _ hl

theorem cell {t b m n ls} (h : (P.env t).span b m n = some ls) (l) (hl : l ∈ ls) : Cell P l := by
  obtain ⟨_,_,hx⟩ := Front.mapM_mem h _ hl
  exact (fit.locate _ _ _ _ hx).2 rfl

theorem separate {l} (h : Stable P l) : ¬Mutable P l := by
  rintro (c|alloc|out)
  · unfold Cell at c
    rcases h with r|b
    · rw [fit.round r] at c; contradiction
    · rw [fit.hand b] at c; contradiction
  · rcases h with r|b
    · exact (fit.allocators l alloc).2 r
    · exact Space.noConfusion ((fit.alloc alloc).symm.trans (fit.hand b))
  · exact h.elim (fun r => (fit.output out).1 (fit.round r)) (fit.output out).2

theorem clean {l} (h : P.space l = .res) (r : ¬Round P l)
    (other : ∀ s, P.init l ≠ .tmem s) :
    ¬Mutable P l ∧ ¬Stable P l := by
  have c : ¬Cell P l := by simp [Cell,h]
  have a : ¬Allocator P l := by
    intro x
    obtain ⟨s,e⟩ := (fit.allocators l x).1
    exact other s e
  have o : ¬Output P l := fun x => (fit.output x).1 h
  have b : ¬Hand P l := fun x => Space.noConfusion (h.symm.trans (fit.hand x))
  exact ⟨fun x => x.elim c (fun z => z.elim a o),fun x => x.elim r b⟩

theorem meeting (t n) : ¬Mutable P ((P.env t).meet n) ∧ ¬Stable P ((P.env t).meet n) :=
  fit.clean (fit.words.1 t n).1 (fit.words.1 t n).2 (by simp [fit.fresh])

theorem bar (t b) : ¬Mutable P ((P.env t).bar b) ∧ ¬Stable P ((P.env t).bar b) :=
  fit.clean (fit.words.2.1 t b).1 (fit.words.2.1 t b).2
    (by simp [(fit.barriers t b).1])

theorem meet_bar (t n u b) : (P.env t).meet n ≠ (P.env u).bar b := by
  intro h
  have eq := fit.fresh t n
  rw [h,(fit.barriers u b).1] at eq
  contradiction

theorem byte {l} (h : Byte P l) : ¬Stable P l :=
  fun x => x.elim (fun r => h.1 (fit.round r)) h.2.2

end Fit

section

omit [DecidableEq R]

theorem Byte.width {l} (h : Byte P l) : (P.space l).bits = 8 := by
  have ht := h.2.1
  unfold Cell at ht
  cases he : P.space l <;> first | rfl | contradiction

/-- The allocator still holds an allocator state, regardless of
whether an update to it made the program faulty. -/
def Typed (P : Prog Th Cta Clu L R) (M : Mem L) : Prop :=
  ∀ l, Allocator P l → ∃ s, (M l).2 = .tmem s

def Consumes (P : Prog Th Cta Clu L R) (M N : Mem L) : Prop :=
  ∀ l, Allocator P l → ∀ s, (M l).2 = .tmem s →
    ∃ t, (N l).2 = .tmem t ∧ ∀ b k, t.fits b k → s.fits b k

variable {M N Z : Mem L} {zone : Set L}

theorem Consumes.same (h : ∀ l, Allocator P l → N l = M l) : Consumes P M N :=
  fun l hl s hs => ⟨s,by rw [h _ hl,hs],fun _ _ x => x⟩

theorem Consumes.trans (x : Consumes P M N) (y : Consumes P N Z) : Consumes P M Z := by
  intro l hl s hs
  obtain ⟨t,ht,h⟩ := x l hl s hs
  obtain ⟨u,hu,k⟩ := y l hl t ht
  exact ⟨u,hu,fun i j z => h i j (k i j z)⟩

theorem Consumes.typed (x : Consumes P M N) (h : Typed P M) : Typed P N := by
  intro l hl
  obtain ⟨s,hs⟩ := h l hl
  obtain ⟨t,ht,_⟩ := x l hl s hs
  exact ⟨t,ht⟩

structure Retains (P : Prog Th Cta Clu L R) (zone : Set L) (M N : Mem L) : Prop where
  keep : ∀ l, l ∈ zone ∨ Stable P l → N l = M l
  less : Consumes P M N

theorem Retains.refl : Retains P zone M M :=
  ⟨fun _ _ => rfl,.same fun _ _ => rfl⟩

theorem Retains.trans (x : Retains P zone M N) (y : Retains P zone N Z) : Retains P zone M Z :=
  ⟨fun l hl => (y.keep l hl).trans (x.keep l hl),x.less.trans y.less⟩

theorem Retains.mono {S : Set L} (h : Retains P zone M N) (le : S ⊆ zone) : Retains P S M N :=
  ⟨fun l h' => h.keep l (h'.imp_left (@le l)),h.less⟩

end

end Lachesis.Exist
