import Proofs.FA4.Output.PV.Feed
import Proofs.FA4.Output.Invariant

/-! # Each 16-bit slice of a PV A operand

Select one probability vector for the whole row. Each pair shares its
actual conversion word and each eight-cell read consumes sixteen halves.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c : Nat} {b : Block ℓ c} {t : Thread ℓ}
  {x : ThreadTape d runs t} {s : Row}

/-- A read of the whole P fragment takes its elements from this lane's
four stores, at the columns selected by the product descriptor. -/
theorem Invariant.left (h : Invariant b f G x s) (H : History d f G) :
    ∃ p : Nat → Nat, (∀ k < 128, ∃ y,
      Softmax.convert.gives [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧
      p k = y / 2^(16*(k%2)) % 2^16) ∧
    ∀ {u : Thread ℓ} {j n : Nat} {r : StepOut Loc} {A : Val},
      Engine f c u → j < 8 → (runs u)[n]? = some r → f.pos u n = b.mul true j →
      ownAt runs u n 0 0 = some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul true j)))) →
      (r.unit[0]?).bind (·[0]?) = some
        ⟨rectangle u.1 (64+128*b.g+8*j) 128 8,.read .weak (.feed .tmem) A⟩ →
      ∀ k < 16, A.part 16 (16*(t.2.val%128)+k) = some (p (16*j+k)) := by
  obtain ⟨_,_,v,hv⟩ := h.softmax
  have supply (k : Nat) (hk : k < 64) := hv.pack v H h.lane hk
  choose! y q w hw using supply
  refine ⟨fun k => y (k/2) / 2^(16*(k%2)) % 2^16,fun k hk => ⟨_,(hw (k/2) (by omega)).1,rfl⟩,?_⟩
  intro u j n r A ht hj hr hp ho ha k hk
  let m := Matrix.product (keys ℓ) (b.mul true j)
  let col := 64+128*b.g+8*j+k/2
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr ha ho
  have iss : G.asyncOp i = some (mmaIssue m) := by simp [Exec.asyncOp,hi,m]
  have h₀ : (reads u.1 m)[0]? = some (rectangle u.1 (64+128*b.g+8*j) 128 8,.tmem) := by
    unfold m; rw [b.at_mul true hj]; rfl
  have te : Touch f G u (b.mul true j) i e :=
    ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
      .inl ⟨ht.mul b true hj,iss,.inl ⟨_,_,_,List.mem_of_getElem? h₀,rfl⟩⟩⟩
  have feed : Feed f G u i e b j col := by
    unfold m at iss
    rw [b.at_mul true hj] at iss
    exact ⟨ht,hj,te.1,⟨te.issued,iss⟩,by simp [Exec.operand?,Exec.acc?,he,Op.operand?],
      by unfold col; omega⟩
  let z := 8*j+k/2
  have hz : z < 64 := by unfold z; omega
  obtain ⟨-,tw,mv,ew⟩ := hw z hz
  rw [show 64+128*b.g+z = col by unfold z col; omega] at mv ew
  let cell := Loc.cell c (t.2.val%128) col
  have le : (G.fp e)[8*(t.2.val%128)+k/2]? = some cell := by
    rw [Exec.fp,he,ht.cta]
    exact rectangle_at (Nat.mod_lt _ (by decide : 0 < 128)) (by omega : k/2 < 8)
  have lw : (G.fp (w z hz))[0]? = some cell := by rw [Exec.fp,ew]; rfl
  have rf := H.pack_rf mv feed tw te (by simp [Exec.Writes,Exec.acc?,ew,Op.writes])
    (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) (List.mem_of_getElem? lw) (List.mem_of_getElem? le)
  have del : G.Delivers (w z hz) e (8*(t.2.val%128)+k/2) 32 (y z%2^32) :=
    ⟨cell,0,rf,lw,le,by unfold cell; rw [H.matrix.space_cell]; rfl,
      by simp [Exec.wv,Exec.acc?,ew,Val.part,bits]⟩
  have hsub := Val.subpart (a := 2) (w := 16) (y := y z) (Nat.mod_lt k (by decide : 0 < 2))
    (del.operand H.matrix.admitted H.valid he)
  rw [show 2*(8*(t.2.val%128)+k/2)+k%2 = 16*(t.2.val%128)+k by omega,
    show z = (16*j+k)/2 by unfold z; omega,show k%2 = (16*j+k)%2 by omega] at hsub
  exact hsub

#print axioms Invariant.left

end Lachesis.FA4.Out
