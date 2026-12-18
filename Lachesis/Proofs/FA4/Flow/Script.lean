import Proofs.FA4.Flow.Interval

/-!
# A single ordered script for all prefixes

Concatenate the checked paths, using the actual branch choices at each interval. Beyond a stopped run the choices can be arbitrary. The resulting list is strictly ordered, contains every required site, and interprets the operands of the first instruction that has yet to run.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

structure Row where
  s : Slice
  pc : Nat
  call : Option Call

def Row.point (r : Row) : Point := r.s.pos r.pc

def Row.effect (ℓ : KLaunch) (base c : Nat) (r : Row) : Option Effect :=
  r.call.map (Call.eval (r.s.word ℓ base c))

def label (s : Slice) (z : Nat × Option Call) : Row := ⟨s,z.1,z.2⟩

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {wins : Thread ℓ → Bool} {s u : Slice} {inspect : Inspection} {w : Bool}
  {x : ThreadTape d runs t} {i j : Nat} {b : List Row} {p : Path}

def Describes (inspect : Inspection) (w : Bool) (x : ThreadTape d runs t)
    (b : List Row) (u : Slice) : Prop :=
  ∃ l, u.Expected inspect ℓ d (loadedBase x) t w l ∧
    ∀ pc c, Row.mk u pc c ∈ b ↔ (pc,c) ∈ l

structure Suffix (inspect : Inspection) (w : Bool) (x : ThreadTape d runs t)
    (s : Slice) (i : Nat) (b : List Row) : Prop where
  bounds : ∀ r ∈ b, s ≤ r.s ∧ r.s.Valid (passes ℓ t.1) (keys ℓ) t.2 ∧ r.pc < d.body.length
  ordered : b.Pairwise (fun a b => a.point < b.point)
  complete : ∀ u : Slice, u.Valid (passes ℓ t.1) (keys ℓ) t.2 → s ≤ u → Describes inspect w x b u
  follows : ∀ j r, b[j]? = some r → x.Live (i+j) →
    (x.st (i+j)).pc = r.pc ∧ Seen ((ℓ.prog d).env t) (x.st (i+j)) (r.effect ℓ (loadedBase x) t.1) ∧
    (r.call.map Call.tag = some .dealloc →
      ∀ u : State, u.pc = r.pc+1 → u.fault = false → u.regs = (x.st (i+j)).regs →
        ∀ tail, Prog.Later ((ℓ.prog d).env t) u tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩)
  finish : x.Live (i+b.length) → Exited ((ℓ.prog d).env t) (x.st (i+b.length))

namespace Suffix

private theorem mem_label {l : Log} {pc : Nat} {c : Option Call} :
    Row.mk u pc c ∈ l.map (label s) ↔ s = u ∧ (pc,c) ∈ l := by
  simp [List.mem_map,label]
  tauto

private theorem prepend (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hp : s.Expected inspect ℓ d (loadedBase x) t w p.log)
    (ho : p.log.Pairwise (fun x y => x.1 < y.1)) (hb : ∀ z ∈ p.log, z.1 < d.body.length)
    (hx : x.Follows i (s.word ℓ (loadedBase x) t.1) p) (hret : Slice.Retires x i p)
    (tail : Suffix inspect w x (s.next (passes ℓ t.1) (keys ℓ) t.2) (i+p.log.length) b) :
    Suffix inspect w x s i (p.log.map (label s) ++ b) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨.inr ⟨rfl,le_rfl⟩,hs,hb z hz⟩
    · obtain ⟨hn,hv,hp⟩ := tail.bounds r h
      exact ⟨Slice.le_of_next hn,hv,hp⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (ho.imp ?_),tail.ordered,?_⟩
    · exact fun h => Or.inr ⟨rfl, .inr ⟨rfl,h⟩⟩
    · intro r hr r' hr'
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
      exact Slice.step_le (tail.bounds r' hr').1
  · intro u hu hsu
    by_cases he : s = u
    · subst u
      refine ⟨p.log,hp,fun pc c => ?_⟩
      rw [List.mem_append,mem_label]
      have hn : Row.mk s pc c ∉ b := by
        intro hm
        exact Point.irrefl (s.pos pc) (Slice.step_le (tail.bounds _ hm).1)
      simp [hn]
    · obtain ⟨l,hl,hm⟩ := tail.complete u hu (hu.next_le hsu he)
      refine ⟨l,hl,fun pc c => ?_⟩
      simp only [List.mem_append,mem_label,he, false_and,false_or,hm]
  · intro j r hj hi
    by_cases hlt : j < p.log.length
    · rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map] at hj
      obtain ⟨⟨pc,c⟩,hz,rfl⟩ := Option.map_eq_some_iff.mp hj
      obtain ⟨he,hc⟩ := hx.atPC hz hi
      refine ⟨he,hc,?_⟩
      cases c with
      | none => intro ht; contradiction
      | some c => exact fun ht => hret j pc c hz hi (Option.some.inj ht)
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hlt), List.length_map] at hj
      have he : i+j = i+p.log.length+(j-p.log.length) := by omega
      rw [he] at hi ⊢
      exact tail.follows _ _ hj hi
  · simpa only [List.length_append,List.length_map,Nat.add_assoc] using tail.finish

/-- The empty suffix immediately beyond the drain. -/
private theorem ended (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2) (ha : ¬s.o ≤ passes ℓ t.1)
    (he : x.Live i → Exited ((ℓ.prog d).env t) (x.st i)) :
    ∃ b, Suffix inspect w x (s.next (passes ℓ t.1) (keys ℓ) t.2) i b := by
  refine ⟨[],by simp,by simp,?_,by simp,he⟩
  intro u hu h
  have heq := hs.end_eq (by omega)
  subst s
  change Slice.Le _ _ at h
  have := hu.1
  have := hu.2.2.2
  simp [Slice.next,Slice.last] at h
  split at h <;> simp [Slice.Le] at h <;> omega

theorem build (cert : Checked inspect d) (H : Inputs ℓ d runs wins) (x : ThreadTape d runs t)
    (s : Slice) (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2) (i : Nat) (hzero : s.o = 0 → i = 0)
    (hr : Slice.Ready (wins t) x s i) : ∃ b, Suffix inspect (wins t) x s i b := by
  obtain ⟨p,hp,ho,hb,hx,hret,he⟩ := Slice.interval cert H x hs hzero hr
  suffices ∃ b, Suffix inspect (wins t) x (s.next (passes ℓ t.1) (keys ℓ) t.2) (i+p.log.length) b by
    obtain ⟨b,ht⟩ := this
    exact ⟨_,prepend hs hp ho hb hx hret ht⟩
  unfold Slice.AtEnd at he
  split at he
  · rename_i ha
    have hstep := s.step (passes ℓ t.1) (keys ℓ) t.2
    have hbounds := hs.next ha
    have hn : (s.next (passes ℓ t.1) (keys ℓ) t.2).o ≠ 0 := by
      have := hbounds.2.2.2
      omega
    exact build cert H x _ hbounds _ (fun h => (hn h).elim) he
  · rename_i ha
    exact ended hs ha he
termination_by (passes ℓ t.1 + 1 - s.o,keys ℓ - s.j)
decreasing_by
  have := hbounds.1
  have := hbounds.2.1
  rcases hstep with h | ⟨h,h'⟩
  · apply Prod.Lex.left; omega
  · rw [h]
    apply Prod.Lex.right
    omega

end Suffix

end Lachesis.FA4.Cut
