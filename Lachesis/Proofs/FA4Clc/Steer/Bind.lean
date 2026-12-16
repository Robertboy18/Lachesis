import Proofs.FA4Clc.Steer.Values

/-! # Change variables at a key or tile boundary -/

namespace Lachesis.FA4Clc.Proof.Work

open Flow Flow.Barriers Flow.Barriers.Walk Front

variable {ℓ : KLaunch} (w : Work ℓ) (t i : Nat) (a b : Part) (j : Nat)

/-- The first additional key is numbered one. The plain loop starts
its own counter after the masked loop. -/
def Counters : Prop := b.iter → i < w.extra t ∧ j = i + 1 ∧
  (a = .peel ↔ i = 0) ∧ (b = .plain → (a = .plain ↔ w.masks t < i) ∧ w.masks t ≤ i)

private theorem shift10 :
    (update a b 10).eval (w.view t i) = w.view (t+b.tail.toNat) j 10 := by
  have current (q i : Nat) : w.view q i 10 = w.line q := by
    rw [w.get q i _ (by decide) (by decide)]
    simp [value]
  have next : w.view t i 9 = w.line (t+1) := by
    rw [w.get t i _ (by decide) (by decide)]
    simp [value]
  simp only [update]
  cases b.tail <;> simp [Term.eval,current,next]

private theorem shift17 :
    (update a b 17).eval (w.view t i) = w.view (t+b.tail.toNat) j 17 := by
  have current (q i : Nat) : w.view q i 17 = w.pairIndex q := by
    rw [w.get q i _ (by decide) (by decide)]
    simp [value]
  have next : w.view t i 19 = w.pairIndex (t+1) := by
    rw [w.get t i _ (by decide) (by decide)]
    simp [value]
  simp only [update]
  cases b.tail <;> simp [Term.eval,current,next]

private theorem shift20 (hc : w.Counters t i a b j) (hn : allow b 20) :
    (update a b 20).eval (w.view t i) = w.view (t+b.tail.toNat) j 20 := by
  have same (no : b.tail = false) : t+b.tail.toNat = t := by simp [no]
  have it : b.iter := by simpa [allow] using hn
  obtain ⟨hi,rfl,e,_⟩ := hc it
  have nt : b.tail = false := by cases b <;> simp_all [Part.tail,Part.iter]
  rw [same nt]
  simp only [update]
  split
  · rename_i he
    rw [e.mp (beq_iff_eq.mp he)]
    rfl
  have len := (w.total t).2
  change (i-1+1)%2^32 = i+1-1
  have pos : i ≠ 0 := fun h => ‹¬(a == .peel) = true› (beq_iff_eq.mpr (e.mpr h))
  omega

private theorem shift21 (hc : w.Counters t i a b j) (hn : allow b 21) :
    (update a b 21).eval (w.view t i) = w.view (t+b.tail.toNat) j 21 := by
  have same (no : b.tail = false) : t+b.tail.toNat = t := by simp [no]
  have plain : b = .plain := by simpa [allow] using hn
  subst b
  obtain ⟨hi,rfl,_,late⟩ := hc rfl
  obtain ⟨eq,le⟩ := late rfl
  rw [same rfl]
  simp only [update]
  split
  · rename_i he
    have pos := eq.mp (beq_iff_eq.mp he)
    have len := (w.total t).2
    change (i-1-w.masks t+1)%2^32 = i+1-1-w.masks t
    omega
  have neg : ¬w.masks t < i := fun h => ‹¬(a == .plain) = true› (beq_iff_eq.mpr (eq.mpr h))
  change 0 = i+1-1-w.masks t
  omega

private theorem shift22 (hc : w.Counters t i a b j) (hn : allow b 22) :
    (update a b 22).eval (w.view t i) = w.view (t+b.tail.toNat) j 22 := by
  have same (no : b.tail = false) : t+b.tail.toNat = t := by simp [no]
  have it : b.iter := by simpa [allow] using hn
  obtain ⟨_,rfl,e,_⟩ := hc it
  have nt : b.tail = false := by cases b <;> simp_all [Part.tail,Part.iter]
  rw [same nt]
  simp only [update]
  split
  · rename_i he
    rw [e.mp (beq_iff_eq.mp he)]
    change ofInt 32 (-(w.nominal t : Int)) = (ofInt 32 (-(w.nominal t : Int)) + 0)%2^32
    unfold ofInt
    omega
  have pos : i ≠ 0 := fun h => ‹¬(a == .peel) = true› (beq_iff_eq.mpr (e.mpr h))
  change upWord (negWord (w.nominal t) (i-1)) = negWord (w.nominal t) (i+1-1)
  rw [stepWord,show i-1+1 = i+1-1 by omega]

theorem rewrite (hc : w.Counters t i a b j) :
    ∀ n, allow b n → (update a b n).eval (w.view t i) = w.view (t+b.tail.toNat) j n := by
  intro n hn
  have same (no : b.tail = false) : t+b.tail.toNat = t := by simp [no]
  by_cases pair : n = 17
  · subst n
    exact w.shift17 t i a b j
  have cases : n = 10 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n ≠ 10 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 22 := by omega
  rcases cases with rfl|rfl|rfl|rfl|⟨ne10,ne20,ne21,ne22⟩
  · exact w.shift10 t i a b j
  · exact w.shift20 t i a b j hc hn
  · exact w.shift21 t i a b j hc hn
  · exact w.shift22 t i a b j hc hn
  · have eq : update a b n = .var n := by unfold update; split <;> first | rfl | contradiction
    rw [eq]
    change w.view t i n = w.view _ j n
    by_cases small : n < 4
    · simp [view,valuation,small]
    by_cases high : 1024 ≤ n
    · simp [view,valuation,not_lt.mpr high]
    simp [allow,small,high,pair,ne10,ne20,ne21,ne22] at hn
    obtain ⟨⟨nt,lo⟩,hi⟩ := hn
    rw [same nt]
    rw [w.get t i n (by omega) (by omega),w.get t j n (by omega) (by omega)]
    simp [value,ne20,ne21,ne22]

theorem tests_ok (guard : Rules.Correct (w.view t i) (tests a b))
    (turn : ∀ yes, b = .answer yes → (w.stream.payload t).testBit clcSuccess = yes) :
    Rules.Correct (w.view t i) (inputs a b).rules := by
  intro z hz
  simp only [inputs,List.mem_append] at hz
  rcases hz with (test|basis)|resp
  · exact guard z test
  · exact w.standard t i z basis
  cases b <;> try contradiction
  rcases List.mem_cons.mp resp with rfl|hz
  · exact w.success_test t i _ (turn _ rfl)
  exact w.coordinates t i _ hz

#print axioms rewrite
end Lachesis.FA4Clc.Proof.Work
