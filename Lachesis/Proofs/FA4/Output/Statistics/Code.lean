import Proofs.FA4.Output.Normalize.Graph
import Proofs.FA4.Output.Soft

/-! # The two words stored after the final reduction

At each store read its source register from the decoded instruction.
Match it against the checked result of the reduction or the maximum,
on both the peeled and the repeated path.
-/

namespace Lachesis.FA4.Out.Statistics

open Lachesis.Front Lachesis.Flow Softmax

def write (extra : Bool) := Stats.Request.pc true ⟨true,0,extra⟩

def source (d : KDecoded) (extra : Bool) :=
  match d.body[write extra]? with
  | some (_,.st _ _ _ _ [.reg r]) => r
  | _ => 0

def first (peel : Bool) := waitPC peel + length peel
def stop (peel : Bool) := Cut.stop 0 (if peel then .peel else .loop)

private def stores (d : KDecoded) (extra : Bool) :=
  d.body[write extra]?.any fun l => match l with
    | (none,.st .weak (.sp .shared) 4 _ [.reg _]) => true
    | _ => false

private def loads (d : KDecoded) (g : Nat) (extra : Bool) :=
  d.body[Normalize.start g + extra.toNat]?.any fun l => match l with
    | (none,.ld .weak (.sp .shared) 4 [_] _) => true
    | _ => false

private def wait (d : KDecoded) :=
  d.body[Cut.start 0 .loop]?.any fun l => match l with
    | (none,.waitLoop .acquire .cta _ _ .parity _ [] _ false _) => true
    | _ => false

private def suffix (d : KDecoded) (p : Bool) : Bool :=
  let a := first p
  let b := stop p
  (Origin.result (reduction d p) (length p-1) == .source (length p) (.reg (source d false))) &&
  (Origin.result (code d p) (Graph.current (layout p) p) == .source (Graph.current (layout p) p+1) (.reg (source d true))) &&
  Tape.untouched d.body a b [source d false,source d true] &&
  (List.range (b-a)).all fun i => d.body[a+i]?.any fun l =>
    (Warp.succs (a+i) l.1 l.2).all fun q =>
      (a ≤ q && q < b) || q == Cut.start 0 .loop || q == write false

private def check (d : KDecoded) :=
  wait d && [false,true].all fun p =>
    stores d p && ((List.range 2).all fun g => loads d g p) && suffix d p

variable {d : KDecoded} {p : Bool} (hd : decodeKernelText text = .ok d)

include hd

private theorem checked : check d := by
  have h : (decodeKernelText text).toOption.map check = some true := by native_decide
  rw [hd] at h
  exact Option.some.inj h

private theorem shape (p : Bool) :
    (stores d p ∧ ∀ g < 2, loads d g p) ∧ suffix d p := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked hd)).2 p (by cases p <;> simp)
  simpa only [Bool.and_eq_true,List.all_eq_true,List.mem_range] using h

theorem store_line (extra : Bool) : ∃ addr,
    d.body[write extra]? = some (none,.st .weak (.sp .shared) 4 addr [.reg (source d extra)]) := by
  have h := (shape hd extra).1.1
  simp only [stores,Option.any_eq_true] at h
  obtain ⟨l,hl,h⟩ := h
  rw [hl]
  split at h
  · simp [source,hl]
  exact (Bool.false_ne_true h).elim

theorem load_line {g : Nat} (hg : g < 2) (extra : Bool) : ∃ dst addr,
    d.body[Normalize.start g + extra.toNat]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
  have h := ((shape hd extra).1.2 g hg)
  simp only [loads,Option.any_eq_true] at h
  obtain ⟨l,hl,h⟩ := h
  rw [hl]
  split at h
  · exact ⟨_,_,rfl⟩
  exact (Bool.false_ne_true h).elim

theorem wait_line : ∃ r a q z hint, d.body[Cut.start 0 .loop]? =
    some (none,.waitLoop .acquire .cta r a .parity q [] z false hint) := by
  have h := (Bool.and_eq_true_iff.mp (checked hd)).1
  simp only [wait,Option.any_eq_true] at h
  obtain ⟨l,hl,h⟩ := h
  rw [hl]
  split at h
  · exact ⟨_,_,_,_,_,rfl⟩
  exact (Bool.false_ne_true h).elim

theorem untouched (p : Bool) :
    Tape.untouched d.body (first p) (stop p) [source d false,source d true] :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (shape hd p).2).1).2

theorem successor {pc q : Nat} {g : Guard Reg} {z : Instr Reg}
    (ha : first p ≤ pc) (hb : pc < stop p)
    (hl : d.body[pc]? = some (g,z)) (hq : q ∈ Warp.succs pc g z) :
    (first p ≤ q ∧ q < stop p) ∨ q = Cut.start 0 .loop ∨ q = write false := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (shape hd p).2).2 (pc-first p)
    (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le ha,hl,Option.any_some] at h
  simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,or_assoc] using
    List.all_eq_true.mp h q hq

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c m a sum w : Nat} {b : Matrix.Block ℓ c} {x : ThreadTape d runs t}

theorem words (h : Exit b f x w m a sum) (extra : Bool) :
    (x.st (w+length (b.z == 0))).regs (source d extra) = some (if extra then m else sum) := by
  let p := b.z == 0
  have hv := (shape hd p).2
  simp only [suffix,Bool.and_eq_true,beq_iff_eq] at hv
  cases extra
  · have hs := Sum.valid hd p
    simp only [Sum.checked,Bool.and_eq_true,beq_iff_eq] at hs
    rw [hs.2] at hv
    rw [← Src.reg.inj (Origin.source.inj hv.1.1.1).2]
    exact h.total
  · have hs := Graph.checked hd p
    simp only [Graph.valid,Graph.center,Bool.and_eq_true,beq_iff_eq] at hs
    rw [hs.1.1.2] at hv
    rw [← Src.reg.inj (Origin.source.inj hv.1.1.2).2]
    exact h.max

#print axioms words

end Lachesis.FA4.Out.Statistics
