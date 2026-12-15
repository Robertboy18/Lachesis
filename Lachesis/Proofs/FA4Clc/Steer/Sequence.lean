import Proofs.FA4Clc.Steer.Path

/-! # Common finite paths of unbounded length -/

namespace Lachesis.FA4Clc.Proof.Work

open Flow.Barriers Front

variable {ℓ : KLaunch} (w : Work ℓ)

def chunk (t k : Nat) : Nat → Nat → List Stop → List Stop
  | _,0,xs => w.entering (t+1) (k+1+w.extra t) :: xs
  | i,n+1,xs => w.inside t k (i+1) :: chunk t k (i+1) n xs

def path : Nat → Nat → Nat → List Stop
  | _,_,0 => [w.halt]
  | t,k,n+1 => w.inside t k 0 ::
    w.chunk t k 0 (w.extra t) (path (t+1) (k+1+w.extra t) n)

def route := w.path 0 0 (w.stream.extra+1)

def Valid (a : Stop) (xs : List Stop) :=
  (a::xs).IsChain w.Edge ∧ xs.getLastD a = w.halt

private theorem chunk_valid {t k i n : Nat} {xs : List Stop}
    (tail : w.Valid (w.entering (t+1) (k+1+w.extra t)) xs) (eq : i+n = w.extra t) :
    w.Valid (w.inside t k i) (w.chunk t k i n xs) ∧ (w.chunk t k i n xs).length = n+1+xs.length := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    rw [chunk]
    subst i
    exact ⟨⟨List.isChain_cons_cons.mpr ⟨.tail,tail.1⟩,by rw [List.getLastD_cons,tail.2]⟩,
      by simp [Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨⟨p,e⟩,len⟩ := ih (i := i+1) (by omega)
    rw [chunk]
    exact ⟨⟨List.isChain_cons_cons.mpr ⟨.key (by omega),p⟩,by rw [List.getLastD_cons,e]⟩,
      by rw [List.length_cons,len]; omega⟩

private theorem path_valid {t k n : Nat}
    (eq : t+n = w.stream.extra+1) (home : t = 0 → k = 0) :
    w.Valid (w.entering t k) (w.path t k n) ∧ (w.path t k n).length ≤ n*(2^24+1)+1 := by
  induction n generalizing t k with
  | zero =>
    rw [Nat.add_zero] at eq
    subst t
    rw [path]
    exact ⟨⟨List.isChain_cons_cons.mpr ⟨.exit,.singleton _⟩,rfl⟩,by simp⟩
  | succ n ih =>
    obtain ⟨step,len⟩ := ih (t := t+1) (k := k+1+w.extra t) (by omega) (by simp)
    obtain ⟨⟨p,e⟩,sz⟩ := w.chunk_valid (i := 0) step (Nat.zero_add _)
    rw [path]
    refine ⟨⟨List.isChain_cons_cons.mpr ⟨.peel (by omega) home,p⟩,by rw [List.getLastD_cons,e]⟩,?_⟩
    have h := (w.total t).2
    rw [List.length_cons,sz,Nat.succ_mul]
    omega

theorem travels : w.Valid (w.entering 0 0) w.route ∧ w.route.length ≤ (w.stream.extra+1)*(2^24+1)+1 :=
  w.path_valid (Nat.zero_add _) (by simp)

def cuts := w.route.map refinement.project

theorem legal : (Cut.boot::w.cuts).IsChain (fun a b => b ∈ Proof.next a) ∧
    w.cuts.getLastD .boot = .exit := by
  have whole := w.travels.1
  refine ⟨List.isChain_map_of_isChain refinement.project (fun _ _ h => Edge.coarse h) whole.1,?_⟩
  have h (a : Stop) (as : List Stop) :
      (as.map refinement.project).getLastD (refinement.project a) =
      refinement.project (as.getLastD a) := by
    induction as generalizing a with
    | nil => rfl
    | cons h xs ih => simp only [List.map_cons,List.getLastD_cons,ih]
  exact (h _ _).trans (congrArg refinement.project whole.2)

#print axioms legal
end Lachesis.FA4Clc.Proof.Work
