import Proofs.FA4.Output.Recorded

/-!
# PV consumes the actual packed conversions

The placement of the conversion instructions can differ. The store
of word k and its eight-column footprint in the product determine the
probability pair used by that product. Select those words once per row.
-/

namespace Lachesis.FA4.Timeline

open Front Lachesis.FA4.Matrix Out
open Lachesis.Float (Fmt f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : Timeline ℓ B E} {c j n col w z : Nat}
  {b : B} {t u : Thread ℓ} {r : StepOut Loc} {x : Mma} {i e : E} {p : Point} {a : Nat → Nat}
  {cvt : AluOp} {P : Nat → Nat}

def Packed (D : Timeline ℓ B E) (c : Nat) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : B) (u : Thread ℓ) (cvt : AluOp) (P : Nat → Nat) : Prop :=
  ∀ k < 64, ∃ y q e, cvt.gives [P (2*k+1),P (2*k)] y ∧
    D.touch u (D.lane b .pack (k/16)) q e ∧
    D.move u q e b (k/16) .pack (u.2.val%128) (64+128*D.group b+k) ∧
    G.ev e = .unit q ⟨[Loc.cell c (u.2.val%128) (64+128*D.group b+k)],.write .weak (y%2^32)⟩

theorem Packed.left (supply : D.Packed c G b u cvt P) (F : D.Facts c d f G) (hs : ¬G.Invalid) :
    ∃ p : Nat → Nat, (∀ k < 128, ∃ y,
      cvt.gives [P (2*(k/2)+1),P (2*(k/2))] y ∧
      p k = y / 2^(16*(k%2)) % 2^16) ∧
    ∀ {t : Thread ℓ} {j n : Nat} {r : StepOut Loc} {x : Mma} {A : Val},
      D.Recorded c f G b true j t n r x →
      Matrix.left t.1 x = rectangle t.1 (64+128*D.group b+8*j) 128 8 → x.aTmem →
      OperandAt r 0 (Matrix.left t.1 x) .tmem A →
      ∀ k < 16, A.part 16 (16*(u.2.val%128)+k) = some (p (16*j+k)) := by
  unfold Packed at supply
  choose! y q w hw using supply
  refine ⟨fun k => y (k/2) / 2^(16*(k%2)) % 2^16,fun k hk => ⟨_,(hw (k/2) (by omega)).1,rfl⟩,?_⟩
  intro t j n r x A U ha ht recA k hk
  let col := 64+128*D.group b+8*j+k/2
  obtain ⟨e,i,he,hi⟩ := F.events.unit_read U.hit recA U.own
  have h₀ : (Matrix.left t.1 x,AsyncOperand.tmem) ∈ reads t.1 x := by simp [reads,inputFP,ht]
  obtain ⟨te,-,feed⟩ := U.access hi he (.inl ⟨_,_,_,h₀,rfl⟩)
  have hfeed := feed rfl (by simp [Exec.operand?,Exec.acc?,he,Op.operand?]) (k/2) (by omega)
  let z := 8*j+k/2
  have hz : z < 64 := by have := U.bound; unfold z; omega
  obtain ⟨-,tw,mv,ew⟩ := hw z hz
  rw [show 64+128*D.group b+z = col by unfold z col; omega] at mv ew
  let cell := Loc.cell c (u.2.val%128) col
  have le : (G.fp e)[8*(u.2.val%128)+k/2]? = some cell := by
    rw [Exec.fp,he,ha,U.engine.cta]
    exact rectangle_at (Nat.mod_lt _ (by decide : 0 < 128)) (by omega : k/2 < 8)
  have lw : (G.fp (w z hz))[0]? = some cell := by rw [Exec.fp,ew]; rfl
  have rf := F.pack_rf mv hfeed tw te (by simp [Exec.Writes,Exec.acc?,ew,Op.writes])
    (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) (List.mem_of_getElem? lw) (List.mem_of_getElem? le)
  have del : G.Delivers (w z hz) e (8*(u.2.val%128)+k/2) 32 (y z%2^32) :=
    ⟨cell,0,rf,lw,le,F.width _ _,by simp [Exec.wv,Exec.acc?,ew,Val.part,bits]⟩
  have hsub := Val.subpart (a:=2) (w:=16) (y:=y z) (Nat.mod_lt k (by decide : 0 < 2))
    (del.operand F.admitted hs he)
  rw [show 2*(8*(u.2.val%128)+k/2)+k%2 = 16*(u.2.val%128)+k by omega,
    show z = (16*j+k)/2 by unfold z; omega,show k%2 = (16*j+k)%2 by omega] at hsub
  exact hsub

#print axioms Packed.left
end Lachesis.FA4.Timeline
