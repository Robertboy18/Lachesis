import Proofs.Exist.Serial

/-!
# A stop within one record

A lane can stop at a single test, or at the allocator updates that
begin a grant. The latter read the allocator states together. For the
other waits it is enough to know that no grant straddles the stop.
-/

namespace Lachesis.Exist

variable {L : Type}

/-- These stages have no blocking allocator update. -/
def Clean (xs : List (List (Ev L))) : Prop :=
  ∀ fp s b n k v, Ev.acc ⟨fp,.rmw s (.alloc b n) (some (.wait (.room k))) v⟩ ∉ xs.flatten

@[simp] theorem clean_nil : Clean ([] : List (List (Ev L))) := by simp [Clean]

theorem Clean.append {xs ys : List (List (Ev L))} (hx : Clean xs) (hy : Clean ys) : Clean (xs ++ ys) := by
  intro fp s b n k v
  rw [List.flatten_append,List.mem_append]
  exact fun h => h.elim (hx fp s b n k v) (hy fp s b n k v)

/-- A grant waits on room. The base and values of the record are left
free, since another base can become available during the wait. -/
def grantWord (l : L) (b k : Nat) (v : Val) : Ev L :=
  .acc ⟨[l],.rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩

inductive Waiting (d : L → Space) (M : Mem L) :
    List (List (Ev L)) → List (List (Ev L)) → Prop where
  | test {pre ys} {a : Access L Empty .thread} {v : Val}
      (side : Clean pre ∨ Clean ([Ev.acc a] :: ys))
      (plain : Clean [[Ev.acc a]]) (block : a.op.blocks) (ne : a.fp ≠ [])
      (read : Mem.Read d M a.fp v) (fail : (a.op.withVal v).answers = false) :
      Waiting d M pre ([Ev.acc a] :: ys)
  | one {pre ys l b k v s}
      (before : Clean pre) (after : Clean ys)
      (read : Mem.Read d M [l] s) (no : Val.commonRoom [s] k = false) :
      Waiting d M pre ([grantWord l b k v] :: ys)
  | both {pre ys l l' b k v v' s s'}
      (before : Clean pre) (after : Clean ys)
      (read : Mem.Read d M [l] s) (peer : Mem.Read d M [l'] s')
      (no : Val.commonRoom [s,s'] k = false) :
      Waiting d M pre ([grantWord l b k v] :: [grantWord l' b k v'] :: ys)

def Stalled (d : L → Space) (M : Mem L) (r : StepOut L) (k : Nat) : Prop :=
  ∃ pre ys, pre.length = k ∧ r.own = pre ++ ys ∧ Waiting d M pre ys

variable {d : L → Space} {M : Mem L} {pre ys xs : List (List (Ev L))}
  {r : StepOut L} {k : Nat}

theorem Waiting.side (h : Waiting d M pre ys) : Clean pre ∨ Clean ys := by
  cases h with
  | test side _ _ _ _ _ => exact side
  | one c _ _ _ | both c _ _ _ _ => exact .inl c

theorem Waiting.more (h : Waiting d M pre ys) : ys ≠ [] := by
  cases h <;> simp

theorem Waiting.add (h : Waiting d M pre ys) (clean : Clean xs) : Waiting d M (xs ++ pre) ys := by
  cases h with
  | test side plain block ne read fail =>
    exact .test (side.imp_left clean.append) plain block ne read fail
  | one before after read no => exact .one (clean.append before) after read no
  | both before after read peer no => exact .both (clean.append before) after read peer no

theorem Stalled.prefix (stall : Stalled d M ⟨ys,[]⟩ k)
    (cut : r.own = xs ++ ys) (clean : Clean xs) : Stalled d M r (xs.length + k) := by
  obtain ⟨pre,tail,rfl,h,wait⟩ := stall
  change ys = _ at h
  exact ⟨xs ++ pre,tail,List.length_append,by rw [cut,h,List.append_assoc],wait.add clean⟩

theorem Stalled.lt (h : Stalled d M r k) : k < r.own.length := by
  obtain ⟨pre,tail,rfl,cut,wait⟩ := h
  rw [cut,List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil wait.more)

end Lachesis.Exist
