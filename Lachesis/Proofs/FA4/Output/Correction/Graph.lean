import Proofs.FA4.Output.Factor
import Proofs.Kit.Value.Registers.Store
import Proofs.Kit.Value.Ballot

/-!
# Correction data flow

Take the statistics load as the first instruction, and identify tensor
transfers by their slots in the matrix schedule. Check the vote's input
against the actual load destination. The stored word's origin must be
the matching part of a packed multiplication of the loaded pair by
that same scalar in both halves.
-/

namespace Lachesis.FA4.Out.Rescale

open Lachesis.Front Lachesis.Flow Lachesis.Warp
open Lachesis.FA4.Matrix
open Softmax (pair packed)

def start (g : Nat) := Stats.Request.pc false ⟨false,128*g,false⟩

def offset (op : LaneOp) (g j : Nat) := Lane.pc ⟨op,g,j⟩ 0 - start g

def width (g : Nat) := offset .rescaleSt g 7 + 1

/-- The store wait, load wait and before-fence follow the last store. -/
def target (g : Nat) := start g + width g + 3

def code (d : KDecoded) (g : Nat) : List Flow.Line :=
  (d.body.drop (start g)).take (width g)

def below : AluOp := .fsetp ⟨true,false,false,false⟩ Float.f32 false 1

private def predicate (d : KDecoded) (g : Nat) : Bool :=
  let a := start g
  match d.body[a]?, d.body[a+1]?, d.body[a+2]? with
  | some (none,.ld .weak (.sp .shared) 4 [dst] _), some (none,.alu op p [.reg r,.imm one]),
      some (none,.vote .ballot _ (.reg pred) false _) =>
    op == below && one == 0x3f800000 && r == dst && p == pred
  | _,_,_ => false

def scaled (g j k : Nat) (factor : Origin) : Origin :=
  let ld := offset .rescaleLd g j
  let o := pair (.tensor ld (2*(k/2))) (.tensor ld (2*(k/2)+1))
  .part (.alu (packed .mul) [o,pair factor factor]) (32*(k%2)) 32

private def links (d : KDecoded) (g : Nat) : Bool :=
  let cs := code d g
  let t := Origin.tables (fun _ => false) cs
  (List.range 8).all fun j => (List.range 16).all fun k =>
    Origin.stores cs t (offset .rescaleSt g j) k (scaled g j k (Origin.result cs 0))

variable {d : KDecoded} {g j k dst : Nat} {addr : Src Reg}

private theorem checked (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    Tape.straight d.body (start g) 2 ∧ ballotJump d.body (start g+2) (target g) ∧
    Tape.straight d.body (start g+5) (width g - 5) ∧
    predicate d g ∧ links d g := by
  have hv : (decodeKernelText text).toOption.map (fun d => (List.range 2).all fun g =>
      Tape.straight d.body (start g) 2 && (ballotJump d.body (start g+2) (target g) &&
      (Tape.straight d.body (start g+5) (width g - 5) && (predicate d g && links d g)))) =
      some true := by native_decide
  rw [hd] at hv
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp (Option.some.inj hv) g (List.mem_range.mpr hg)

theorem decision (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr)) :
    Tape.straight d.body (start g) 2 ∧ ballotJump d.body (start g+2) (target g) ∧
    Tape.straight d.body (start g+5) (width g - 5) ∧
    ∃ p out m,
      d.body[start g+1]? = some (none,.alu below p [.reg dst,.imm 0x3f800000]) ∧
      d.body[start g+2]? = some (none,.vote .ballot out (.reg p) false m) := by
  obtain ⟨h₁,h₂,h₃,h,_⟩ := checked hd hg
  refine ⟨h₁,h₂,h₃,?_⟩
  clear hd
  dsimp only [predicate] at h
  rw [hl] at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
    rename_i hPred hLoad hVote
    cases hLoad
    exact ⟨_,_,_,hPred,hVote⟩
  · contradiction

theorem store (hd : decodeKernelText text = .ok d) (hg : g < 2)
    (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hj : j < 8) (hk : k < 16) :
    Origin.stores (code d g) (Origin.tables (fun _ => false) (code d g))
      (offset .rescaleSt g j) k (scaled g j k (.source 1 (.reg dst))) := by
  have hv := (checked hd hg).2.2.2.2
  simp only [links,List.all_eq_true,List.mem_range] at hv
  specialize hv j hj k hk
  have hs : (code d g)[0]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
    rw [code,List.getElem?_take_of_lt (by unfold width; omega : 0 < _),List.getElem?_drop,Nat.add_zero]
    exact hl
  simpa only [Origin.result,hs,Option.map_some,Option.getD_some,writesOf,List.headD_cons] using hv

#print axioms decision
#print axioms store

end Lachesis.FA4.Out.Rescale
