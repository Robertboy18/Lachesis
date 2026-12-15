import Proofs.FA4.Output.PV.Left
import Proofs.FA4.Output.PV.Right
import Proofs.FA4.Output.PV.Issue
import Proofs.FA4.Output.PV.Carry

/-!
# A row of the executed PV

The two operands read the same key coordinate down the reduction.
Induct on its length, using the earlier cell only for C. The conclusion
is conditional on the measured dot having a result, so no finiteness
assumption on an intermediate O word enters the execution argument.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row}

theorem Invariant.pv (h : Invariant b f G x s) (H : History d f G) (hv : TileShape ℓ d)
    {col : Nat} (hc : col < 128) :
    ∃ p : Nat → Nat, (∀ k < 128, ∃ y,
      Softmax.convert.gives [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧
      p k = y / 2^(16*(k%2)) % 2^16) ∧
    ∀ w, Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ Numerics.blackwell) p
      (fun k => word16 ℓ d 7 [col,128*(keys ℓ-1-b.z)+k,
        head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]) (s.O col) 8 = some w →
      AccWord f G b true 7 (t.2.val%128) col w := by
  obtain ⟨p,hp,readP⟩ := h.left H
  refine ⟨p,hp,?_⟩
  let row := t.2.val%128
  let V := fun k => word16 ℓ d 7 [col,128*(keys ℓ-1-b.z)+k,
    head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]
  let dot := Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ Numerics.blackwell
  have hr : row < 128 := Nat.mod_lt _ (by decide)
  obtain ⟨u,ht⟩ := H.matrix.engine h.lane.cta
  suffices ∀ j ≤ 8, ∀ w, Numerics.chain dot p V (s.O col) j = some w →
      match j with
      | 0 => s.O col = w
      | l+1 => AccWord f G b true l row col w from this 8 le_rfl
  intro j
  induction j with
  | zero => exact fun _ _ hw => Option.some.inj hw
  | succ j ih =>
    intro hj w hw
    rw [Numerics.chain] at hw
    obtain ⟨acc,prev,step⟩ := Option.bind_eq_some_iff.mp hw
    have hm := ht.mul b true hj
    obtain ⟨n,hn,hpos⟩ := H.reached (H.matrix.matrix.required (.inl hm))
    have rec₀ := List.getElem?_eq_getElem hn
    let m := Matrix.product (keys ℓ) (b.mul true j)
    obtain ⟨ho,unit,hu,-,read,D,hD⟩ := H.matrix.multiply hm rec₀ hpos
    have issue : ownAt runs u n 0 0 = some (.issue (mmaIssue m)) := by
      rw [ownAt,rec₀,Option.bind_some,ho]
      rfl
    obtain ⟨A,hA⟩ := read 0 (rectangle u.1 (64+128*b.g+8*j) 128 8) .tmem
      (by rw [b.at_mul true hj]; rfl)
    obtain ⟨B,hB⟩ := read 1 (right u.1 m) .src rfl
    have at_unit {i : Nat} {v : Access Loc Nat .unit} (he : unit[i]? = some v) :
        ((runs u)[n].unit[0]?).bind (·[i]?) = some v := by rw [hu]; exact he
    have ha := readP ht hj rec₀ hpos issue (at_unit hA)
    have hb := H.value_input hv ht hj rec₀ hpos issue (at_unit hB) hc
    have carry := H.pv_c h.accumulator (ih (by omega) acc prev)
      ht hj rec₀ hpos issue hr hc
    obtain ⟨v,v',d₀,a₀,b₀,id₀,en,cs,hx,hs⟩ := H.pv_step ht hj rec₀ hpos
    rw [b.at_mul true hj] at hx
    let y := Part.op ⟨true,b.g,j⟩ (keys ℓ) b.tile b.z
    have hf : y.arith ((ℓ.prog d).env u).arch = some dot := by
      change y.arith ℓ.arch = _
      rw [H.book.input.contract.arch]
      rfl
    have hrows : y.rows = List.range y.m := by
      simp [Mma.rows,Mma.dRow,y,Part.op,Matrix.pv,Matrix.shape,List.getD]
    have pair : ((ℓ.prog d).env u).pair = none := by
      change (ℓ.env d u.1 u.2).pair = none
      simp [KLaunch.env,Front.threadEnv,(single_of H.book.input.decode).2]
    refine H.emits ht hj rec₀ hpos issue (at_unit hD) hr hc ?_
    exact Mma.cell (row := row) (col := col) (c := acc)
      (a := fun i => p (16*j+i)) (b := fun i => V (16*j+i))
      pair hx hs hf hrows hr hc (at_unit hA) (at_unit hB) (at_unit hD) ha hb carry step

#print axioms Invariant.pv

end Lachesis.FA4.Out
