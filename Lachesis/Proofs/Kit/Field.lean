import Proofs.Kit.Host

/-!
# An aligned field in a kernel parameter

A variable offset into a by-value parameter need not be enumerated.
Disjoint parameter ranges and the field's alignment suffice to identify
its exact bytes, including when the struct is larger than its alignment.
-/

namespace Lachesis.Front

variable {d : KDecoded} {q : Var}

/-- The bytes at a field's address are precisely the argument bytes used by
`load_param`. The offset may vary by thread. -/
theorem KDecoded.field_bytes (hq : q ∈ d.params)
    (hd : ∀ v ∈ d.params, v ≠ q → Apart v.base v.size q.base q.size)
    {o k : Nat} (hk : 0 < k) (hal : q.align % k = 0) (ho : o % k = 0) (hend : o + k ≤ q.size) :
    d.bytes k k (q.base + o) =
      some ((List.range k).map fun j => .byte q.name none (o + j)) := by
  have loc {a x : Nat} (hx : x < q.size) (ha : q.align % a = 0) (hx' : x % a = 0) :
      d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .param) a (q.base + x) = some (.byte q.name none x) := by
    simp only [Vars.locateIn, Vars.locate]
    apply findSome?_unique (a := q) _ hq
    · intro v hv hne
      have := hd v hv hne
      unfold Apart at this
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · rfl
    · have hsp : q.space = .param := by simpa using (List.mem_filter.mp hq).2
      simp [hx, ha, hx', hsp]
  simp only [KDecoded.bytes, loc (show o < q.size by omega) hal ho, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  apply mapM_some
  intro j hj
  have := List.mem_range.mp hj
  rw [Nat.add_assoc]
  exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)

end Lachesis.Front
