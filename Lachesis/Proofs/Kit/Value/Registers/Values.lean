import Proofs.Kit.Value.Registers

/-!
# Replacing expression leaves by sets of words

A pure formula uses the image of each model operation on the possible inputs.
A tape justifies such a formula by replacing a leaf with its actual word, or a
larger set containing it. To share one particular choice at several uses,
replace a snapshot by a singleton.
-/

namespace Lachesis

def AluOp.image (o : AluOp) (args : List (Set Nat)) : Set Nat :=
  { n | ∃ ns, List.Forall₂ (fun s u => u ∈ s) args ns ∧ o.gives ns n }

namespace Flow.Origin

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {i n m : Nat} {p q : Origin} {ps : List Origin} {ss : List (Set Nat)}

def Refines (x : Tape e rs) (i : Nat) (p : Origin) (s : Set Nat) : Prop :=
  ∀ ⦃n⦄, Gives x i p n → n ∈ s

theorem Refines.alu (o : AluOp) (h : List.Forall₂ (Refines x i) ps ss) :
    Refines x i (.alu o ps) (o.image ss) := by
  intro n hn
  obtain ⟨ns,hs,hg⟩ := gives_alu.mp hn
  refine ⟨ns,?_,hg⟩
  clear hg hn
  induction h generalizing ns with
  | nil => cases hs; exact .nil
  | cons h _ ih =>
    cases hs with
    | cons h' hs => exact .cons (h h') (ih _ hs)

theorem Refines.imm (n : Nat) : Refines x i (.source 0 (.imm n)) {n} :=
  fun _ h => h.imm

theorem Refines.reg {d : Nat} (h : (x.st i).regs d = some n) :
    Refines x i (.source 0 (.reg d)) {n} := by
  intro v hv
  exact Option.some.inj ((gives_source.mp hv).symm.trans h)

theorem Refines.part (h : Refines x i p {n}) (u w : Nat) :
    Refines x i (.part p u w) {bits n u w} := by
  intro v hv
  obtain ⟨_,hp,rfl⟩ := gives_part.mp hv
  exact congrArg (fun z => bits z u w) (h hp)

theorem Refines.mov (h : Refines x i p {n}) : Refines x i (.alu .mov [p]) {n} := by
  intro v hv
  obtain ⟨_,hp,ho⟩ := hv.unary
  rw [determined rfl ho]
  exact h hp

theorem Refines.pack (h : Refines x i p {n}) (h' : Refines x i q {m}) (w : Nat) :
    Refines x i (.alu (.pack w) [p,q]) {cat w m n} := by
  intro v hv
  obtain ⟨u,z,hu,hz,rfl⟩ := hv.pack
  exact congrArg₂ (cat w) (h' hz) (h hu)

theorem Refines.binary {o : AluOp} (hd : detOp o) (h : Refines x i p {n}) (h' : Refines x i q {m}) :
    Refines x i (.alu o [p,q]) {o.apply [n,m]} := by
  intro v hv
  obtain ⟨u,z,hu,hz,ho⟩ := hv.binary
  have he : u = n := h hu
  have he' : z = m := h' hz
  rw [determined hd ho,he,he']
  exact rfl

theorem Refines.ternary {o : AluOp} {r : Origin} {k : Nat} (hd : detOp o)
    (h : Refines x i p {n}) (h' : Refines x i q {m}) (h'' : Refines x i r {k}) :
    Refines x i (.alu o [p,q,r]) {o.apply [n,m,k]} := by
  intro v hv
  obtain ⟨u,z,w,hu,hz,hw,ho⟩ := hv.ternary
  have he : u = n := h hu
  have he' : z = m := h' hz
  have he'' : w = k := h'' hw
  rw [determined hd ho,he,he',he'']
  exact rfl

theorem Refines.approx {g : Float.Fn} {ftz : Bool} (h : Refines x i p {n})
    (ha : Gives x i (.approx g ftz [p]) m) : Float.Holds g ftz [n] m := by
  obtain ⟨_,hu,ho⟩ := gives_approx.mp ha
  cases hu with
  | cons h' hu =>
    cases hu
    have he := Set.mem_singleton_iff.mp (h h')
    rwa [he] at ho

end Flow.Origin

end Lachesis
