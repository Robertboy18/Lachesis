import Proofs.FA4Clc.Steer.Answer
import Proofs.FA4Clc.Input.Protected
import Proofs.FA4Clc.Output.Protected
import Proofs.FA4Clc.Output.Access
import Proofs.FA4.Stats.Protected
import Proofs.FA4Clc.Stats.Order

/-!
# Selecting a proof by the byte accessed

Each shared byte belongs to one CTA, and each of the input, output
and statistic proofs covers all users of its bytes. The global proof
ranges over every CTA. Its input case also supplies the numeric
values copied into the shared slots.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {f : Profile ℓ runs} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  {e : E} {l : Loc} {a : Fin ℓ.nctas}

/-- Storage remaining after the control, allocator, parameter and
Tensor Memory proofs. -/
structure Payload (ℓ : KLaunch) (d : KDecoded) (l : Loc) : Prop where
  ordinary : ¬control ℓ l
  localData : ¬groupStorage l
  argument : d.V.spaceOf l ≠ .param
  cell : ∀ c r k, l ≠ .cell c r k

theorem Payload.heap (ℓ : KLaunch) (d : KDecoded) (k b : Nat) : Payload ℓ d (.heap k b) := by
  refine ⟨?_,?_,(by intro h; cases h),fun _ _ _ h => nomatch h⟩
  · rintro ⟨_,hit|⟨w,hit,_⟩⟩
    · simp [Mailbox.span] at hit
    cases w <;> simp only [LocalWord.fp] at hit <;> split at hit <;> simp at hit
  simp [groupStorage,GrantSlot.span,Mailbox.span]

structure Transfers (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (win : Nat → Nat → Fin 32)
    (v : Fin ℓ.nctas → Mailbox.Stream) : Prop where
  stores : Out.Trace G tape win v
  stats : ∀ c, Stats.Execution (Work.ofStream (ℓ := ℓ) c (v c)) f tape G
  output : ∀ c, Output.Context (Work.ofStream (ℓ := ℓ) c (v c)) f tape G

def LocalUse (d : KDecoded) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : Profile ℓ runs)
    (w : Work ℓ) (b : Nat) (e : E) :=
  if b < 3072 then (Stats.cells w).Touch f G e
  else if b < 68608 then Output.Touch w f G e
  else Input.Touch d f G w e

def Use (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (f : Profile ℓ runs) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Mailbox.Stream) (e : E) : Loc → Prop
  | .heap k b => Out.Heap G name tape win v (.heap k b) e
  | .byte _ (some (c,none)) b => ∃ a : Fin ℓ.nctas, a.val = c ∧
      LocalUse d G f (Work.ofStream (ℓ := ℓ) a (v a)) b e
  | _ => False

theorem Use.heap (h : Out.Heap G name tape win v l e) (hl : G.In e l) :
    Use G name f tape win v e l := by
  obtain ⟨_,_,rfl⟩ := h.heap hl
  exact h

theorem Use.stats (h : (Stats.cells (Work.ofStream (ℓ := ℓ) a (v a))).Touch f G e) (hl : G.In e l) :
    Use G name f tape win v e l := by
  obtain ⟨b,_,hi,rfl⟩ := Stats.range h hl
  refine ⟨a,rfl,?_⟩
  rw [LocalUse,ite_eq_left (show b < 3072 by omega)]
  exact h

theorem Use.output (h : Output.Touch (Work.ofStream (ℓ := ℓ) a (v a)) f G e) (hl : G.In e l) :
    Use G name f tape win v e l := by
  obtain ⟨b,lo,hi,rfl⟩ := h.local hl
  refine ⟨a,rfl,?_⟩
  rw [LocalUse,ite_eq_right lo.not_gt,ite_eq_left hi]
  exact h

theorem Use.input (h : Input.Touch d f G (Work.ofStream (ℓ := ℓ) a (v a)) e) (hl : G.In e l) :
    Use G name f tape win v e l := by
  obtain ⟨b,lo,_,rfl⟩ := h.window hl
  refine ⟨a,rfl,?_⟩
  rw [LocalUse,ite_eq_right (show ¬b < 3072 by omega),ite_eq_right lo.not_gt]
  exact h

theorem Transfers.protected (H : Transfers G f tape win v) (hd : decodeKernelText text = .ok d)
    (hc : Contract ℓ d) (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (inj : Function.Injective name)
    (classify : ∀ {x loc}, Payload ℓ d loc → ¬G.IsInit x → G.IsMemOp x → G.In x loc →
      Use G name f tape win v x loc)
    (hl : Payload ℓ d l) (ni : ¬G.IsInit e) (hm : G.IsMemOp e) (hit : G.In e l) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  have heap {x k b} (hi : ¬G.IsInit x) (mem : G.IsMemOp x) (hx : G.In x (.heap k b)) :
      Out.Heap G name tape win v (.heap k b) x :=
    classify (Payload.heap ℓ d k b) hi mem hx
  have use := classify hl ni hm hit
  have cog := checked.ready.coherent hr he
  cases l with
  | heap k b => exact Out.Heap.protected H.stores hc hd checked hr he ha inj heap ni hm hit
  | byte region home b =>
    rcases home with _|⟨c,_|_⟩
    · exact False.elim use
    · obtain ⟨a,rfl,_⟩ := use
      have all {x : E} (hi : ¬G.IsInit x) (mem : G.IsMemOp x)
          (hx : G.In x (.byte region (some (a.val,none)) b)) :
          LocalUse d G f (Work.ofStream (ℓ := ℓ) a (v a)) b x := by
        obtain ⟨c,eq,touch⟩ := classify hl hi mem hx
        obtain rfl := Fin.ext eq
        exact touch
      unfold LocalUse at all
      by_cases lo : b < 3072
      · simp only [lo,ite_true] at all
        exact ((H.stats a).synchronized hd).protected cog all
      simp only [lo,ite_false] at all
      by_cases hi : b < 68608
      · simp only [hi,ite_true] at all
        exact (H.output a).protected cog all
      simp only [hi,ite_false] at all
      exact (H.stats a).input.protected hd hc checked hr cog
        (fun read found hw hx => Out.Heap.source H.stores hc heap read found hw hx) all
    exact False.elim use
  | _ => exact False.elim use

#print axioms Transfers.protected
end Lachesis.FA4Clc.Proof
