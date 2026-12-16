import Proofs.FA4.Output.Recorded

/-!
# The first C of PV

The initial block starts at +0. In every subsequent block a C read
fixes the incoming row. Its value will be related to the preceding D
either directly or through the conditional rescaling store.
-/

namespace Lachesis.FA4.Timeline

open Front Lachesis.FA4.Matrix Out
open Lachesis.Float (Fmt f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : Timeline ℓ B E} {c j n row col pos w z : Nat} {b b' : B}
  {t u : Thread ℓ} {o : Bool} {r : StepOut Loc} {x : Mma}
  {i e : E} {p : Point} {a v O : Nat → Nat}

def Incoming (D : Timeline ℓ B E) (c : Nat) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (b : B) (z row : Nat) (O : Nat → Nat) : Prop :=
  ∃ (t : Thread ℓ) (n : Nat) (r : StepOut Loc), Engine f c t ∧ (runs t)[n]? = some r ∧
    f.pos t n = D.mul b true 0 ∧
    if z = 0 then ∀ col < 128, O col = 0
    else
      let fp := rectangle c (baseCol true (D.group b)) 128 128
      ∃ i e v, OperandAt r 2 fp .acc v ∧ G.ev e = .unit i ⟨fp,.read .weak (.feed .acc) v⟩ ∧
        D.touch t (D.mul b true 0) i e ∧ D.acc t i e b true 0 ∧
        ∀ col < 128, v.part 32 (128*row+col) = some (O col)

theorem Incoming.zero (h : D.Incoming c f G b z row O) (hz : z = 0) : ∀ col < 128, O col = 0 := by
  obtain ⟨_,_,_,-,-,-,hc⟩ := h
  rwa [ite_eq_left hz] at hc

theorem Recorded.incoming (U : D.Recorded c f G b true 0 t n r x) (F : D.Facts c d f G)
    (hs : ¬G.Wrong) (ha : x.accumulate = (z != 0)) (hr : row < 128) :
    ∃ O, D.Incoming c f G b z row O := by
  by_cases hz : z = 0
  · exact ⟨fun _ => 0,t,n,r,U.engine,U.hit,U.point,by rw [ite_eq_left hz]; exact fun _ _ => rfl⟩
  obtain ⟨i,e,v,hb,he,te,ac⟩ := U.readC F (by simp [ha,hz])
  refine ⟨fun k => (v.part 32 (128*row+k)).getD 0,t,n,r,U.engine,U.hit,U.point,?_⟩
  rw [ite_eq_right hz]
  refine ⟨i,e,v,hb,he,te,ac,?_⟩
  intro k hk
  obtain ⟨_,a,_,hv⟩ := F.admitted.delivered hs he (rectangle_at hr hk)
  rw [F.width] at hv
  simp [hv]

theorem Incoming.first (h : D.Incoming c f G b z row O)
    (U : D.Recorded c f G b true j t n r x) (ha : x.accumulate = (z != 0 || j != 0))
    (hc : col < 128) (hj : j = 0) : AccAt r x.accumulate row col (O col) := by
  subst j
  by_cases hz : z = 0
  · simpa [AccAt,ha,hz] using h.zero hz col hc
  obtain ⟨u,m,r',hu,hr',hp',arg⟩ := h
  obtain rfl := U.engine.eq hu
  obtain rfl := f.inj (List.getElem?_eq_some_iff.mp U.hit).1
    (List.getElem?_eq_some_iff.mp hr').1 (U.point.trans hp'.symm)
  cases U.hit.symm.trans hr'
  rw [ite_eq_right hz] at arg
  obtain ⟨_,_,v,recC,-,-,-,hv⟩ := arg
  rw [AccAt,ite_eq_left (by simp [ha,hz])]
  exact ⟨v,_,_,recC,hv col hc⟩

theorem Incoming.carry (next : D.Incoming c f G b' (z+1) row O) (F : D.Facts c d f G)
    (hs : ¬G.Invalid) (hn : D.phase b' = D.phase b+1) (hg : D.group b' = D.group b)
    (hr : row < 128) (hc : col < 128) (tw : D.touch t p i e) (hw : G.Writes e)
    (fp : (G.fp e)[pos]? = some (.cell c row (baseCol true (D.group b)+col)))
    (vp : (G.wv e).part 32 pos = some w)
    (src : (D.acc t i e b true 7 ∧
      ∀ ⦃t' i' x' j⦄, D.move t' i' x' b j .rescaleSt row (baseCol true (D.group b)+col) → False) ∨
      ∃ j, D.move t i e b j .rescaleSt row (baseCol true (D.group b)+col)) :
    O col = w := by
  obtain ⟨_,_,_,-,-,-,o⟩ := next
  rw [ite_eq_right (Nat.succ_ne_zero _),hg] at o
  obtain ⟨q,r,y,-,ev,tr,ac,h⟩ := o
  have fi : (G.fp r)[128*row+col]? = some (.cell c row (baseCol true (D.group b)+col)) := by
    rw [Exec.fp,ev]
    exact rectangle_at hr hc
  have rf := F.carry_rf hn hg src ac tw tr hw (by simp [Exec.Reads,Exec.acc?,ev,Op.reads])
    (List.mem_of_getElem? fp) (List.mem_of_getElem? fi) (by omega)
  have dv : G.Delivers e r (128*row+col) 32 w := ⟨_,_,rf,fp,fi,F.width _ _,vp⟩
  exact Option.some.inj ((h col hc).symm.trans (dv.operand F.admitted hs ev))

#print axioms Recorded.incoming
#print axioms Incoming.carry
end Lachesis.FA4.Timeline
