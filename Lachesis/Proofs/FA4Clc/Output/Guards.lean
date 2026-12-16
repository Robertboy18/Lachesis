import Proofs.FA4Clc.Output.Tail
import Proofs.FA4.Output.Log.Guard
import Proofs.Kit.Value.Registers.Formula

/-! # The predicates and address in the last correction segment

The zero-length test applies to the whole sequence. The two LSE stores
each have a signed row test. Reuse the forward row calculation with the
coordinates of the tile assigned to the CTA.
-/

namespace Lachesis.FA4Clc.Proof.Tail

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n i k h a v : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t} {s r : FA4.Out.Row} {H : TileRun w f tape G}
  {R : AtRow w b.tile i h a} {u : Thread ℓ} {e : Nat}

open Paths (Observation observe)
open FA4.Cut (skipRow lseTerm)
open Flow.Barriers.Walk

def seed (t : Nat) := bank ((observe 5863).map fun z => (z.1,some (z.2 t false)))

private theorem observed {e : Env Nat Loc} {x : State} {ρ : Valuation} {ds : List Observation}
    {q : Nat} {first : Bool}
    (eq : (ds.map fun z => Src.reg z.1).mapM (x.val e) =
      some ((ds.map fun z => z.2 q first).map (Term.eval ρ))) :
    Holds ρ (bank (ds.map fun z => (z.1,some (z.2 q first)))) x := by
  apply holds_bank
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  refine ⟨_,?_,fits_term.mpr rfl⟩
  induction ds with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := mapM_head.mp eq
    rcases List.mem_cons.mp ha with rfl|mem
    · exact hr
    exact ih hs mem (List.mem_map_of_mem mem)

def cut (b : Block w) := w.view b.tile (1+w.extra b.tile-1)

theorem listed (b : Block w) (cu : Matrix.Correction w u) (won : Bool) :
    Paths.listed w u.2 won (b.tail 5863) ∧ Paths.listed w u.2 won (b.tail 6566) := by
  have hi := Nat.le_of_lt_succ b.ht
  have := cu.group
  have mid : Routing.visits w b.tile (1+w.extra b.tile) := .inl ⟨hi,by omega⟩
  refine ⟨⟨mid,?_⟩,⟨mid,?_⟩⟩ <;>
    simp [Paths.Row.pcs,Paths.rowAt,hi,
      show ¬1+w.extra b.tile ≤ w.extra b.tile by omega,Paths.Row.extra,
      show ¬u.2.val/32 < 8 by omega,show u.2.val/32 < 12 by omega]

theorem start_state (H : TileRun w f tape G) (cu : Matrix.Correction w u)
    (hn : n < (runs u).length) (pos : f.pos u n = b.tail 5863) :
    Holds (cut b) (seed u.2) ((tape u).st n) := by
  have read := H.registers_at cu.home hn pos (listed b cu _).1 (by rfl)
  exact observed (ds:=observe 5863) (first:=false) read

def replace (n : Nat) : Term :=
  match n with
  | 6 => Paths.queryTerm
  | 7 => Paths.headTerm
  | 8 => Paths.batchTerm
  | _ => .var n

def allow (n : Nat) := decide (n = 6 ∨ n = 7 ∨ n = 8 ∨ 1024 ≤ n)

theorem decode (_A : Tail H b u R s) (t : Term) (ok : t.supported allow) :
    (t.bind replace).eval (cut b) =
      t.eval (Out.env ℓ (w.stream.tile (ℓ:=ℓ) w.home b.tile) 0) := by
  apply Term.eval_bind (allow := allow) _ t ok
  intro n h
  rcases of_decide_eq_true h with rfl|rfl|rfl|ge
  · exact Work.query_at H.contract R.inside rfl _
  · exact Work.head_at H.contract R.inside rfl _
  · exact Work.batch_at H.contract R.inside rfl _
  have e : replace n = .var n := by unfold replace; split <;> first | rfl | omega
  simp only [e,Term.eval,cut,Work.view,Out.env,valuation,ite_eq_right (not_lt.mpr ge)]

theorem row_guard (A : Tail H b u R s) {k : Nat} (hk : k ≤ b.g) :
    (skipRow k (u.2.val%128)).eval (Out.env ℓ (w.stream.tile (ℓ:=ℓ) w.home b.tile) 0) = 0 := by
  apply FA4.Out.Log.keep (q:=i/256) H.shape.signed (by have := b.hg; omega) (by omega)
  · have := R.query; have := A.row; omega
  · exact R.row.symm
  exact parameter_eval ..

theorem address (A : Tail H b u R s) :
    ((lseTerm b.g (u.2.val%128)).bind replace).eval (cut b) = FA4.lseAt ℓ i h a := by
  have hs : (lseTerm b.g (u.2.val%128)).supported allow := by rfl
  rw [decode A _ hs]
  have row := ((H.contract.rowsAt R.inside 0 b.hg (r := u.2.val%128) (by omega)).2.2
    (row_guard A le_rfl)).2
  rw [R.batch,R.head,← R.row,← Nat.add_assoc,← A.row] at row
  exact row

def emptyTest := Term.binary (.setp .eq 32 false) (param 1) (.lit 0)

def zero (ℓ : KLaunch) := FA4.Out.seqK ℓ == 0

def test (g t : Nat) (z : Bool) (p : Origin) (y : Bool) : Bool :=
  let v := Origin.formula (seed t) p
  (decide (v = some emptyTest) && y == z) ||
    (!y && (List.range (g+1)).any fun k => decide (v = some ((skipRow k (t%128)).bind replace)))

theorem sound (A : Tail H b u R s)
    (hb : Holds (cut b) (seed u.2) ((tape u).st n)) :
    ∀ ⦃p y v⦄, test b.g u.2 (zero ℓ) p y → Origin.Gives (tape u) n p v → (v != 0) = y := by
  intro p y v check hv
  have eq := hv.fits hb
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,List.mem_range] at check
  rcases check with ⟨c,rfl⟩|⟨rfl,k,hk,c⟩
  · rw [c,fits_term] at eq
    rw [← eq]
    change ((AluOp.setp .eq 32 false).apply [(param 1).eval (cut b),0] != 0) = zero ℓ
    have h : (param 1).eval (cut b) = FA4.Out.seqK ℓ := Work.argument ..
    rw [h]
    have := H.shape.keys
    change ((if ((↑(FA4.Out.seqK ℓ % 2^32 : Nat) : Int) == 0) then 1 else 0 : Nat) != 0) = _
    rw [Nat.mod_eq_of_lt (by omega : FA4.Out.seqK ℓ < 2^32)]
    by_cases hz : FA4.Out.seqK ℓ = 0 <;> simp [zero,hz]
  · have ok : (skipRow k (u.2.val%128)).supported allow := by
      unfold skipRow
      split <;> rfl
    rw [c,fits_term,decode A _ ok,row_guard A (by omega)] at eq
    rw [← eq]
    rfl

#print axioms sound
#print axioms address
end Lachesis.FA4Clc.Proof.Tail
