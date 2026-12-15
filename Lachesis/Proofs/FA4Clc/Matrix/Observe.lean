import Proofs.FA4Clc.Matrix.Table
import Proofs.FA4Clc.Steer.Local

/-!
# Reading an instruction's port

The address check and the product check retain different sources.
Compare each request with the port of the actual instruction. Any
remaining data, such as the vector in a store, is supplied by the
same register analysis as the proof of progress.
-/

namespace Lachesis.FA4Clc.Proof.Matrix.Table

open Front Flow Flow.Barriers
open FA4 (Thread Profile Point)
open Paths (mulPC rows)

def takes (request : Instr Nat → List (Src Nat)) (tag : Tag) (i : Instr Nat) :=
  (port i).any fun p => p.tag == tag && p.inputs == request i &&
    Operands.reads i == p.inputs ++ p.data

def laneTag (a : FA4.Matrix.Lane) : Tag :=
  if a.op.write then .tcSt a.n else .tcLd a.n

def laneCheck (d : KDecoded) :=
  let code := d.body.toArray
  (List.range 3).all fun a => rows.all fun r =>
    (transfers r a).all fun (pc,x) =>
      lookup a pc == some x && code[pc]?.any fun (g,i) =>
        g.isNone && (access.request i).isSome && takes access.inputs (laneTag x) i

def testProduct (d : KDecoded) (o e : Bool) (g j : Nat) :=
  let pc := mulPC o e g j
  874 ≤ pc && pc ≤ 1297 && Paths.products.lookup pc == some ⟨o,g,j⟩ &&
    d.body[pc]?.any (fun x => takes Paths.args (.mma 0 (if o then some (8*j) else none)) x.2)

def inspect (d : KDecoded) :=
  laneCheck d &&
    [false,true].all fun o => [false,true].all fun e =>
      [0,1].all fun g => (List.range 8).all fun j => testProduct d o e g j

private theorem inspected : (decodeKernelText text).toOption.map inspect = some true := by
  native_decide

variable {ℓ : KLaunch} {d : KDecoded} {q : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {hd : decodeKernelText text = .ok d}
  {t : Thread ℓ} {n pc a : Nat} {r : Paths.Row} {z : Instr Nat} {g : Guard Nat}
  {x : FA4.Matrix.Lane} {request : Instr Nat → List (Src Nat)} {tag : Tag}

theorem lane_checked (hd : decodeKernelText text = .ok d)
    (ha : a < 3) (hr : r ∈ rows) (hm : (pc,x) ∈ transfers r a) :
    lookup a pc = some x ∧
      ∃ i, d.body[pc]? = some (none,i) ∧ (access.request i).isNone = false ∧
        takes access.inputs (laneTag x) i := by
  have checked := (Bool.and_eq_true_iff.mp (FA4.of_decode inspected hd)).1
  have ok := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked a (List.mem_range.mpr ha)) r hr) (pc,x) hm
  simp only [Bool.and_eq_true,beq_iff_eq,List.getElem?_toArray,Option.any_eq_true] at ok
  obtain ⟨eq,⟨g,i⟩,line,⟨empty,asked⟩,uses⟩ := ok
  obtain rfl : g = none := Option.isNone_iff_eq_none.mp empty
  exact ⟨eq,i,line,by simpa using asked,uses⟩

theorem product_checked (hd : decodeKernelText text = .ok d) {a j : Nat}
    (o e : Bool) (ha : a < 2) (hj : j < 8) :
    let pc := mulPC o e a j
    (874 ≤ pc ∧ pc ≤ 1297) ∧ Paths.products.lookup pc = some ⟨o,a,j⟩ ∧
    ∃ g i, d.body[pc]? = some (g,i) ∧ takes Paths.args (.mma 0 (if o then some (8*j) else none)) i := by
  have test := (Bool.and_eq_true_iff.mp (FA4.of_decode inspected hd)).2
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp test o (by cases o <;> simp)) e (by cases e <;> simp))
    a (by simp; omega)) j (List.mem_range.mpr hj)
  simp only [testProduct,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨bounds,part⟩,⟨guard,i⟩,line,uses⟩ := ok
  exact ⟨bounds,part,guard,i,line,uses⟩

theorem supply (hd : decodeKernelText text = .ok d) (checked : Checked d q)
    (hit : n < (runs t).length) (line : d.body[((tape t).st n).pc]? = some (g,z))
    (look : takes request tag z) :
    let e := (ℓ.prog d).env t
    let s := (tape t).st n
    ((request z).mapM (s.val e)).isSome ∧
    ∀ vs, g.eval e s = some true → (request z).mapM (s.val e) = some vs →
      Seen e s (some ⟨tag,vs⟩) := by
  have pass := FA4.of_decode defined hd
  simp only [Operands.allowed,Operands.tested,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨⟨_,_,test⟩,_⟩ := pass
  have avail := (Operands.atEnd checked.ready test ((tape t).prior hit.le) ((tape t).fault_free hit) line).2
  simp only [takes,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at look
  obtain ⟨⟨tg,inputs,data,ds⟩,portEq,⟨rfl,inputEq⟩,read⟩ := look
  change inputs = request z at inputEq
  rw [← inputEq]
  simp only [read,List.mapM_append] at avail
  have ok : (inputs.mapM (((tape t).st n).val ((ℓ.prog d).env t))).isSome ∧
      (data.mapM (((tape t).st n).val ((ℓ.prog d).env t))).isSome := by
    cases hx : inputs.mapM (((tape t).st n).val ((ℓ.prog d).env t)) <;>
      cases hy : data.mapM (((tape t).st n).val ((ℓ.prog d).env t)) <;>
      simp [hx,hy] at avail ⊢
  exact ⟨ok.1,fun vs on vals => ⟨z,ds,⟨g,line,on⟩,inputs,data,portEq,vals,ok.2⟩⟩

end Lachesis.FA4Clc.Proof.Matrix.Table
