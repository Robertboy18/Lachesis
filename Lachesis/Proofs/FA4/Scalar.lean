import Proofs.FA4.Addresses
import Proofs.Kit.Flow.Port

/-! # Scalar accesses to the allocation base, statistics and LSE -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def four (c a : Nat) : List Loc := (List.range 4).map fun j => shared c (a+j)

def LseWrite (ℓ : KLaunch) (d : KDecoded) (i k : Nat) (r : StepOut Loc) : Prop :=
  ∃ ls x, r = ⟨[[.acc ⟨ls,.write .weak x⟩]], []⟩ ∧
    ∀ l ∈ ls, ∃ n, Output.Writes ℓ d (.lse i k) n ∧ ℓ.allocLoc 1 n = some l

private theorem scalar_store {e : Env Reg Loc} {s : State} {sp : Win} {a x : Src Reg}
    {n : Nat} {ls : List Loc} (ha : s.val e a = some n) (hx : (s.val e x).isSome)
    (hbytes : e.bytes sp 4 4 n = some ls) :
    Can e s (.st .weak sp 4 a [x]) ∧ ∀ r s', Took e s (.st .weak sp 4 a [x]) r s' →
      ∃ y, r = ⟨[[.acc ⟨ls,.write .weak y⟩]], []⟩ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
  have hstep : Instr.step e s (.st .weak sp 4 a [x]) () =
      some (⟨[[.acc ⟨ls,.write .weak (v % 2 ^ 32)⟩]], []⟩, s.adv) := by
    simp [Instr.step, ha, Env.elems_one, hbytes, hv, Option.pure_def]
  refine ⟨⟨(), _, _, hstep⟩, ?_⟩
  rintro r s' ⟨⟨⟩, h⟩
  rw [hstep] at h
  exact ⟨_, (Prod.mk.inj (Option.some.inj h)).1.symm⟩

theorem scalar_steps {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d)
    (hc : Contract ℓ d) (c t : Nat) (s : State) :
    let e := ℓ.env d c t
    (∀ (a : Src Reg) (n dst : Nat), n % 4 = 0 → n + 4 ≤ 232448 → s.val e a = some (1024+n) →
      let op := Instr.ld .weak (.sp .shared) 4 [dst] a
      Can e s op ∧ ∀ r s', Took e s op r s' →
        ∃ v y, r = ⟨[[.acc ⟨four c n,.read .weak .ret v⟩]], []⟩ ∧ Loaded 4 v y ∧ s'.regs dst = some y) ∧
    (∀ (a x : Src Reg) (n : Nat), n % 4 = 0 → n + 4 ≤ 232448 →
      s.val e a = some (1024+n) → (s.val e x).isSome →
      let op := Instr.st .weak (.sp .shared) 4 a [x]
      Can e s op ∧ ∀ r s', Took e s op r s' →
        ∃ y, r = ⟨[[.acc ⟨four c n,.write .weak y⟩]], []⟩) ∧
    (∀ (a x : Src Reg) (i k : Nat), i < tiles ℓ → k < 256 → 256 * query ℓ i + k < seqQ ℓ →
      s.val e a = some (lseAt ℓ (256 * query ℓ i+k) (head ℓ i) (batch ℓ i)) → (s.val e x).isSome →
      let op := Instr.st .weak (.sp .global) 4 a [x]
      Can e s op ∧ ∀ r s', Took e s op r s' → LseWrite ℓ d i k r) := by
  intro e
  have hshared (n : Nat) (ha : n % 4 = 0) (hn : n + 4 ≤ 232448) :
      e.bytes (.sp .shared) 4 4 (1024+n) = some (four c n) :=
    shared_bytes hd hc (.inl rfl) c t (by omega) hn (by decide) ha
  refine ⟨?_, ?_, ?_⟩
  · intro a n dst ha hn haddr
    have hls : e.elems (.sp .shared) 4 1 (1024+n) = some [four c n] := by
      rw [Env.elems_one, hshared n ha hn, Option.map_some]
    refine ⟨⟨[(.num 0, 0)], ⟨[[.acc ⟨four c n,.read .weak .ret (.num 0)⟩]], []⟩,
      (s.set dst 0).adv, by simp [Instr.step, loadStep, haddr, hls, guard, Loaded, Option.pure_def]⟩, ?_⟩
    rintro r s' ⟨cs, h⟩
    simp only [Instr.step, loadStep, haddr, List.length_singleton, hls, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨⟩, hg, hrecord, hstate⟩ := h
    obtain ⟨hlen, hloaded⟩ := (Option.guard_eq_some' _).mp hg
    obtain ⟨⟨v, y⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨v, y, hrecord.symm, hloaded (v, y) (by simp), ?_⟩
    rw [← hstate]
    simp [TState.adv, TState.set]
  · intro a x n ha hn haddr hx
    exact scalar_store haddr hx (hshared n ha hn)
  · intro a x i k hi hk hr haddr hx
    let n := lseAt ℓ (256 * query ℓ i + k) (head ℓ i) (batch ℓ i)
    obtain ⟨ls, hbytes, hloc⟩ := lse_bytes hd hc c t hi hr
    obtain ⟨hcan, htook⟩ := scalar_store haddr hx hbytes
    refine ⟨hcan, fun r s' h => ?_⟩
    obtain ⟨y, hy⟩ := htook r s' h
    refine ⟨ls, y, hy, fun l hl => ?_⟩
    obtain ⟨j, hj, he⟩ := hloc l hl
    exact ⟨n+j, ⟨hi, hk, hr, j, hj, rfl⟩, he⟩

end Lachesis.FA4
