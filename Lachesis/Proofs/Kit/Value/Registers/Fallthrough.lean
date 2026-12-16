import Proofs.Kit.Value.Registers
import Proofs.Kit.Warp.Lanes

/-!
# Tracing control transfers from the computed predicates

An initial segment determines each guard in turn. In particular, if every potential
control transfer has a known false predicate, the whole prefix runs.
An unguarded transfer leaves an unsatisfiable obligation in the list.
-/

namespace Lachesis.Flow.Origin

open Lachesis.Warp

private def jumps : Instr Nat → Bool
  | .exit => true
  | i => isBranch i

def conditions (code : List Line) (t : Array Table) : List (Option Origin) :=
  (code.zipIdx.filter (fun z => jumps z.1.2)).map fun z => do
    let (d,true) ← z.1.1 | none
    let b ← t[z.2]?
    pure (read b z.2 (.reg d))

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i a : Nat} {code : List Line} {cut : Nat → Bool}
  {g : Guard Nat} {z : Instr Nat} {s : State}

private theorem fall {q : Nat} (h : nextPc e s g z = some q)
    (hp : jumps z → g.eval e s = some false) : q = s.pc + 1 := by
  unfold nextPc at h
  split at h <;> simp_all [jumps,isBranch]

private theorem before_step (h : Segment x base (code.take i)) (hi : i ≤ code.length) :
    ∃ b, (tables cut code)[i]? = some b ∧ Tracked x base b (x.st (base+i)) := by
  have hz : code.zipIdx.take i = (code.take i).zipIdx := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take,List.getElem?_zipIdx]; split <;> rfl
  have hs := h.sound cut
  rw [List.length_take,min_eq_left hi] at hs
  refine ⟨_,?_,hs⟩
  rw [tables,List.getElem?_toArray,List.getElem?_scanl,ite_eq_left (by simpa),hz]
  rfl

private theorem untaken (h : Segment x base (code.take i)) (hl : code[i]? = some (g,z))
    (hc : ∀ o ∈ conditions code (tables cut code), ∃ p, o = some p ∧ ∀ n, Gives x base p n → n = 0)
    {q : Nat} (hn : nextPc e (x.st (base+i)) g z = some q) :
    q = (x.st (base+i)).pc+1 := by
  apply fall hn
  intro hj
  have hmem : ((g,z),i) ∈ code.zipIdx.filter (fun l => jumps l.1.2) :=
    List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hl,hj⟩
  obtain ⟨b,hb,ht⟩ := before_step (cut := cut) h (List.getElem?_eq_some_iff.mp hl).1.le
  obtain ⟨p,hp,hzero⟩ := hc _ (List.mem_map_of_mem hmem)
  rcases g with _|⟨d,_|_⟩ <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_some,hb,Option.pure_def,Option.some.injEq] at hp
  subst p
  cases hs : (x.st (base+i)).regs d with
  | none => simp [nextPc,Guard.eval,TState.val,hs] at hn
  | some v =>
    have hv := hzero v (ht (d := d) hs)
    simp [Guard.eval,TState.val,hs,hv]

/-- Test a direct control transfer using a checker for predicate values.
Only the cases which depend on a register need the incoming origin table. -/
def edge (pc next i : Nat) (bs : Array Table) (test : Origin → Bool → Bool) (l : Line) : Bool :=
  if jumps l.2 then
    match l with
    | (none,.bra p) => next == p
    | (some (r,pos),.bra p) => bs[i]?.any fun b =>
        (next == p && test (read b i (.reg r)) pos) ||
        (next == pc+1 && test (read b i (.reg r)) (!pos))
    | _ => false
  else next == pc+1

theorem edge_next {pc next q : Nat} {test : Origin → Bool → Bool}
    (sound : ∀ ⦃p b v⦄, test p b → Gives x base p v → (v != 0) = b)
    (check : edge pc next i (tables cut code) test (g,z))
    (h : Segment x base (code.take i)) (hl : code[i]? = some (g,z))
    (hp : (x.st (base+i)).pc = pc)
    (hn : nextPc e (x.st (base+i)) g z = some q) : q = next := by
  obtain ⟨b,hb,ht⟩ := before_step (cut := cut) h (List.getElem?_eq_some_iff.mp hl).1.le
  unfold edge at check
  split at check
  · split at check
    · rename_i eq
      cases eq
      simpa [nextPc,Guard.eval,beq_iff_eq.mp check] using hn.symm
    · rename_i r pos p eq
      cases eq
      simp only [hb,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at check
      cases hs : (x.st (base+i)).regs r with
      | none => simp [nextPc,Guard.eval,TState.val,hs] at hn
      | some v =>
        rcases check with ⟨rfl,c⟩ | ⟨rfl,c⟩ <;>
          have := sound c (ht (d := r) hs) <;>
          simp [nextPc,Guard.eval,TState.val,hs,this,hp] at hn <;> exact hn.symm
    · contradiction
  · rename_i no
    rw [fall hn (by simp [no]),hp,beq_iff_eq.mp check]

theorem follow {pc : Nat → Nat} (x : Tape e rs) (he : Exited e (x.st rs.length)) (hf : x.Live rs.length)
    (hi : base < rs.length) (ha : (x.st base).pc = pc 0)
    (hl : ∀ ⦃k l⦄, code[k]? = some l → e.code[pc k]? = some l)
    (advance : ∀ ⦃k g z q⦄, Segment x base (code.take k) → code[k]? = some (g,z) →
      (x.st (base+k)).pc = pc k → nextPc e (x.st (base+k)) g z = some q → q = pc (k+1)) :
    Segment x base code ∧ ∀ k ≤ code.length, (x.st (base+k)).pc = pc k := by
  classical
  have sub {n} (hn : base+n ≤ rs.length) (hp : ∀ k ≤ n, (x.st (base+k)).pc = pc k) :
      Segment x base (code.take n) := by
    refine ⟨hf.earlier (by have := List.length_take_le n code; omega),?_⟩
    intro k l hk
    have hw := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.length_take] at hw
    rw [hp k (by omega)]
    apply hl
    rwa [List.getElem?_take_of_lt (by omega : k < n)] at hk
  have through (n) (hn : n ≤ code.length) :
      base+n ≤ rs.length ∧ ∀ k ≤ n, (x.st (base+k)).pc = pc k := by
    induction n with
    | zero => simp [hi.le,ha]
    | succ n ih =>
      obtain ⟨hle,hpc⟩ := ih (by omega)
      have hr := List.getElem?_eq_getElem (show n < code.length from hn)
      generalize code[n] = l at hr
      obtain ⟨g,z⟩ := l
      have herr := hl hr
      rw [← hpc n le_rfl] at herr
      have hlt : base+n < rs.length := hle.lt_of_ne (fun h => by
        rw [h,show e.code[(x.st rs.length).pc]? = none from he] at herr; contradiction)
      obtain ⟨_,_,_,hv,hs⟩ := stepFacts (x.step (List.getElem?_eq_getElem hlt))
      cases hv.symm.trans herr
      have hj := advance (sub hle hpc) hr (hpc n le_rfl) (hs.pc (hf.earlier hlt).2)
      refine ⟨hlt,?_⟩
      intro k hk
      rcases hk.eq_or_lt with rfl | h
      · rw [show base+(n+1) = base+n+1 by omega,hj]
      · exact hpc _ (by omega)
  obtain ⟨hn,hp⟩ := through _ le_rfl
  exact ⟨by simpa using sub hn hp,hp⟩

theorem fallthrough (x : Tape e rs) (he : Exited e (x.st rs.length)) (hf : x.Live rs.length)
    (hi : base < rs.length) (ha : (x.st base).pc = a)
    (hl : ∀ ⦃k l⦄, code[k]? = some l → e.code[a+k]? = some l)
    (hc : ∀ o ∈ conditions code (tables cut code), ∃ p, o = some p ∧ ∀ n, Gives x base p n → n = 0) :
    Segment x base code ∧ ∀ k ≤ code.length, (x.st (base+k)).pc = a+k := by
  refine follow (pc := fun k => a+k) x he hf hi ha hl ?_
  intro k g z q h l p next
  rw [untaken h l hc next,p,Nat.add_assoc]

#print axioms follow
#print axioms fallthrough

end Lachesis.Flow.Origin
