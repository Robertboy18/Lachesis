import Proofs.FA4.Output.Pipeline
import Proofs.FA4.Output.Reduce
import Proofs.Kit.Value.Access

/-!
# One issued matrix product

The stream identifies an instruction and a position. Its record
supplies a single issue event, reads A and B, optionally reads C,
and writes a 128 by 128 rectangle. A read of C after the first
instruction always consumes the preceding piece of this product.
-/

namespace Lachesis.FA4.Timeline

open Front Lachesis.FA4.Matrix Out
open Lachesis.Float (Fmt f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : Timeline ℓ B E}
  {c j n row col pos w z : Nat} {b : B} {t u : Thread ℓ} {o : Bool} {r : StepOut Loc} {x : Mma}
  {i e : E} {p : Point} {a v : Nat → Nat}

def word (D : Timeline ℓ B E) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (c : Nat) (b : B) (o : Bool) (j row col w : Nat) : Prop :=
  ∃ t i e, D.touch t (D.mul b o j) i e ∧ D.acc t i e b o j ∧ G.Writes e ∧
    (G.fp e)[128*row+col]? = some (.cell c row (baseCol o (D.group b)+col)) ∧
    (G.wv e).part 32 (128*row+col) = some w

structure Recorded (D : Timeline ℓ B E) (c : Nat) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (b : B) (o : Bool) (j : Nat)
    (t : Thread ℓ) (n : Nat) (r : StepOut Loc) (x : Mma) : Prop where
  engine : Engine f c t
  bound : j < 8
  hit : (runs t)[n]? = some r
  point : f.pos t n = D.mul b o j
  record : x.Record (reads t.1 x) (dest t.1 x) r
  base : x.d = baseCol o (D.group b)
  continued : j ≠ 0 → x.accumulate
  access : ∀ {i e a}, G.ev i = .own t (t,n) 0 (.issue (mmaIssue x)) →
    G.ev e = .unit i a → productAccess t.1 x a →
    D.touch t (D.mul b o j) i e ∧
      ((G.operand? e = none ∨ G.operand? e = some .acc ∧ x.accumulate) → D.acc t i e b o j) ∧
      (o → G.operand? e = some .tmem → ∀ k < 8, D.feed t i e b j (64+128*D.group b+8*j+k))

variable (F : D.Facts c d f G) (U : D.Recorded c f G b o j t n r x)

theorem Facts.width (F : D.Facts c d f G) (row col : Nat) :
    (G.space (.cell c row col)).bits = 32 := by rw [F.events.space]; rfl

theorem Facts.deliver (F : D.Facts c d f G) (hw : D.word G c b o j row col w)
    (hc : col < 128)
    (next : D.acc t i e b o (j+1) ∨ j = 7 ∧ ∃ k op, op.output = o ∧
      D.move t i e b k op row (baseCol o (D.group b)+col))
    (tr : D.touch t p i e) (hr : G.Reads e)
    (hl : (G.fp e)[pos]? = some (.cell c row (baseCol o (D.group b)+col))) :
    ∃ y u q, D.touch u (D.mul b o j) q y ∧ G.Delivers y e pos 32 w := by
  obtain ⟨u,q,y,tw,ac,hy,hfp,hv⟩ := hw
  exact ⟨y,u,q,tw,_,_,F.product_rf ac next tw tr hy hr (List.mem_of_getElem? hfp)
    (List.mem_of_getElem? hl) (by omega),hfp,hl,F.width _ _,hv⟩

namespace Recorded

include U
theorem own : ownAt runs t n 0 0 = some (.issue (mmaIssue x)) := by
  rw [ownAt,U.hit,Option.bind_some,U.record.1]; rfl

theorem rectangle : dest t.1 x = Front.rectangle c (baseCol o (D.group b)) 128 128 := by
  rw [dest,U.engine.cta,U.base]

include F
theorem emits {m : Nat}
    (hD : (r.unit[0]?).bind (·[pos]?) = some ⟨dest t.1 x,.write .weak m⟩)
    (hr : row < 128) (hc : col < 128) (hd : (Val.num m).part 32 (128*row+col) = some w) :
    D.word G c b o j row col w := by
  obtain ⟨e,i,he,hi⟩ := F.events.unit_write U.hit hD U.own
  obtain ⟨tw,acc,-⟩ := U.access hi he (.inr ⟨_,rfl⟩)
  have hw : G.Writes e := by simp [Exec.Writes,Exec.acc?,he,Op.writes]
  refine ⟨t,i,e,tw,acc (.inl (F.toHandoffs.writes_none tw hw)),hw,?_,?_⟩
  · rw [Exec.fp,he,U.rectangle]
    exact rectangle_at hr hc
  simpa only [Exec.wv,Exec.acc?,he] using hd

theorem readC (ha : x.accumulate) :
    let fp := Front.rectangle c (baseCol o (D.group b)) 128 128
    ∃ i e v, OperandAt r 2 fp .acc v ∧ G.ev e = .unit i ⟨fp,.read .weak (.feed .acc) v⟩ ∧
      D.touch t (D.mul b o j) i e ∧ D.acc t i e b o j := by
  intro fp
  have h₂ : (reads t.1 x)[2]? = some (fp,.acc) := by
    rw [reads,inputFP,ha,U.rectangle]; rfl
  obtain ⟨_,us,hu,_,read,-⟩ := U.record
  obtain ⟨v,hv⟩ := read 2 _ _ h₂
  have hb : OperandAt r 2 fp .acc v := by unfold OperandAt; rw [hu]; exact hv
  obtain ⟨e,i,he,hi⟩ := F.events.unit_read U.hit hb U.own
  obtain ⟨te,ac,-⟩ := U.access hi he (.inl ⟨_,_,_,List.mem_of_getElem? h₂,rfl⟩)
  exact ⟨i,e,v,hb,he,te,ac (.inr ⟨by simp [Exec.operand?,Exec.acc?,he,Op.operand?],ha⟩)⟩

theorem carry (hs : ¬G.Invalid) (hr : row < 128) (hc : col < 128)
    (prev : Prefix (fun j => D.word G c b o j row col) z j w)
    (first : j = 0 → AccAt r x.accumulate row col z) : AccAt r x.accumulate row col w := by
  cases j with
  | zero => exact (show z = w from prev) ▸ first rfl
  | succ j =>
    have yes := U.continued (Nat.succ_ne_zero _)
    obtain ⟨i,e,C,hC,he,te,ac⟩ := U.readC F yes
    rw [AccAt,ite_eq_left yes]
    refine ⟨C,_,_,hC,?_⟩
    obtain ⟨_,_,_,-,del⟩ := F.deliver (b:=b) (o:=o) (j:=j) (row:=row) (w:=w)
      prev hc (.inl ac) te (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) (pos:=128*row+col)
      (by rw [Exec.fp,he]; exact rectangle_at hr hc)
    exact del.operand F.admitted hs he

end Recorded

#print axioms Recorded.emits
#print axioms Recorded.carry
end Lachesis.FA4.Timeline
