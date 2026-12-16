import Proofs.FA4.Output.Soft.Next
import Proofs.FA4.Output.Soft.Total

/-!
# One key block on the actual softmax tape

The factor stored for correction, the row statistics carried to the next
block and the two consumers of P32 refer to the same words. The matrix proof
provides each S word by the corresponding tensor read record.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)
open Lachesis.FA4.Matrix (Block Soft)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {x : ThreadTape d runs t} {S : Nat → Nat}
  {i : Nat} {inspect : Cut.Inspection} {rows : List Cut.Row}

structure Computed (b : Block ℓ c) (f : Profile ℓ runs) (x : ThreadTape d runs t)
    (i : Nat) (S : Nat → Nat) (old prev m a n sum w : Nat) (P : Nat → Nat) : Prop where
  entry : Entry b x i old prev
  center : Center (b.z == 0) (arg ℓ 9 0 4) (score ℓ (b.z == 0) S) old m a n
  register : Register (layout (b.z == 0)) x i (code d (b.z == 0)) (b.z == 0) old m a n
  p32 : ∀ k < 64, Pair (arg ℓ 9 0 4) (score ℓ (b.z == 0) S) n k (P (2*k)) (P (2*k+1)) ∧
    Consumed casts x i (code d (b.z == 0)) k (P (2*k)) (P (2*k+1))
  total : RowSum (b.z == 0) prev a P sum
  exit : Exit b f x w m a sum

theorem Visit.sources (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S) (p : Bool) :
    Sources (layout p) x i (Softmax.score ℓ p S) := by
  refine ⟨s.scale,.reg s.pack,?_,?_⟩
  · intro j hj
    cases p
    · exact fun _ he => v.scalar (peel:=false) s h hj he
    · exact fun _ he => v.scalar (peel:=true) s h hj he
  · cases p
    · exact fun _ k hk _ h' => ((v.cells h).pair hk h').1
    · exact fun h => nomatch h

theorem Visit.softmax (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S)
    (hd : decodeKernelText text = .ok d) (hp : Cut.Page inspect f x rows)
    (he : Cut.Exits d runs t) (hb : Soft b t) (tr : Protocol.Trace d f) :
    ∃ old prev m a n sum w, ∃ P : Nat → Nat, Computed b f x i S old prev m a n sum w P := by
  obtain ⟨old,m,a,n,P,hcenter,hreg,hP⟩ :=
    (v.sources s h (b.z == 0)).probabilities v.path (Graph.checked hd (b.z == 0))
  obtain ⟨w,hw⟩ := window hd hp he hb tr
  have h₀ (hz : b.z = 0) : old = 0xff800000 := by
    obtain ⟨_,_,_,_,hctrl,_⟩ := hcenter
    rw [ite_eq_left (by simp [hz])] at hctrl
    exact hctrl.1
  obtain ⟨prev,sum,hentry,hrow,hexit⟩ := hw.total (P := P) v hp hd hreg h₀ (fun k hk => (hP k hk).2)
  exact ⟨old,prev,m,a,n,sum,w,P,hentry,hcenter,hreg,hP,hrow,hexit⟩

#print axioms visit
#print axioms Visit.setup
#print axioms Visit.scalar
#print axioms Sources.peak
#print axioms Sources.center
#print axioms Sources.column
#print axioms Window.total
#print axioms Visit.softmax

end Lachesis.FA4.Out.Softmax
