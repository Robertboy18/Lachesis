import Proofs.Kit.Kit

/-!
# Rechoosing product results

The input values change when we replace choices by actual memory reads or
by the actual instance. Each of the two MMA instructions can still choose
its result words. Keep MMA-Sim's value whenever it supplies one.
-/

namespace Lachesis.Realizable

open Front

/-- In the accumulator case the input to MMA-Sim is a slice of the
actual packed read. No numerical property of the program is needed. -/
theorem result_lt {x : Mma} {arch : Nat} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) {vs : List Val} {v : Nat} (h : some v ∈ x.outs f vs) :
    v < 2 ^ 32 := by
  cases ha : x.accumulate with
  | false => exact outs_lt hf ha h
  | true =>
    unfold Mma.outs at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨_, -, _, -, h⟩ := h
    simp only [ha,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,c,hc,h⟩ := h
    refine arith_lt hf ?_ h
    rename_i z hz
    cases z
    all_goals simp only [Val.part,Option.some.injEq,reduceCtorEq] at hc
    all_goals subst c; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The `Instr.step` result guard of tcgen05.mma on *any* reads. -/
theorem words {x : Mma} {arch : Nat} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) (vs : List Val) :
    ∃ ws : List Nat, ws.length = (x.outs f vs).length ∧
      ∀ p ∈ (x.outs f vs).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
  refine ⟨(x.outs f vs).map (·.getD 0), List.length_map _, ?_⟩
  rintro ⟨e,w⟩ hp
  have he := mem_zip_map hp
  have hm := List.of_mem_zip hp
  subst w
  cases e with
  | none => simp
  | some v => exact ⟨result_lt hf hm.1,by simp⟩

theorem half_round_lt {s q : Int} {v : Nat} (h : Numerics.roundD Float.f16 s q = some v) : v < 2 ^ 16 := by
  have finite (n : Bool) : Float.f16.sign n + Float.f16.maxFin < 2 ^ 16 := by cases n <;> decide
  have inf (n : Bool) : (Float.f16.inf n).all (· < 2 ^ 16) = true := by cases n <;> decide
  unfold Numerics.roundD at h
  extract_lets b at h
  split at h
  · rename_i hb
    rw [← Option.some.inj h]
    split
    · exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.add_le_add_left hb _) (finite _)
  · simpa [h] using inf (decide (s < 0))

/-- On a measured path, accumulator and result have one width. -/
theorem sync_lt {elt acc : Float.Fmt} {arch : Nat}
    {f : (a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc arch).k }) → Nat → Option Nat}
    (hf : (Numerics.Key.sync elt acc arch).check = .ok f)
    {a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc arch).k }} {c v : Nat}
    (hc : c < 2 ^ acc.bits) (hv : f a b c = some v) : v < 2 ^ acc.bits := by
  have paths : acc = Float.f16 ∨ acc = Float.f32 := by
    unfold Numerics.Key.check at hf
    split at hf
    · rename_i p hp
      have hm : (Numerics.Key.sync elt acc arch, p) ∈ Numerics.paths := by
        obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp hp
        rw [he]
        simp
      have hc : acc ∈ Numerics.paths.map (·.1.c) := List.mem_map.mpr ⟨_,hm,rfl⟩
      simp [Numerics.paths] at hc
      tauto
    · cases hf
  obtain ⟨p,rfl⟩ := check_dot hf
  rcases paths with rfl | rfl
  · change v < 2 ^ 16
    unfold Numerics.dot at hv
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨ps,_,hv⟩ := hv
    refine foldlM_lt (fun c' y v' hv' => ?_) hc hv
    unfold Numerics.addChunk at hv'
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hv'
    obtain ⟨_,_,h⟩ := hv'
    exact half_round_lt h
  · exact dot_lt rfl hc hv

private theorem half_input (w : Nat) (cs : List Nat) (j : Nat) :
    ((cs.flatMap fun y => (List.range (32 / w)).map fun i => bits y (w * i) w).getD j 0) < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  generalize h : (List.flatMap _ _)[j]? = z
  cases z with
  | none => exact Nat.two_pow_pos _
  | some n =>
    have hn := List.mem_of_getElem? h
    simp only [List.mem_flatMap,List.mem_map] at hn
    obtain ⟨_,_,_,_,rfl⟩ := hn
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Four results on a sync instance. The guard remains satisfiable even
when a supplier is absent and the instruction will fault. -/
theorem sync_words {L R : Type} (env : Env R L) (elt acc : Float.Fmt)
    {f : (a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc env.arch).k }) → Nat → Option Nat}
    (hf : (Numerics.Key.sync elt acc env.arch).check = .ok f) (cs : List Nat) (i : Offers) :
    ∃ ws : List Nat, ws.length = 4 ∧ (∀ v ∈ ws, v < 2 ^ acc.bits) ∧
      ((mmaSyncOuts env (.sync elt acc env.arch) f cs i).all
        (fun es => (es.zip ws).all fun (e, v) => e.all (· == v))) := by
  cases he : mmaSyncOuts env (.sync elt acc env.arch) f cs i with
  | none =>
    refine ⟨[0,0,0,0],rfl,?_,rfl⟩
    simp
  | some es =>
    unfold mmaSyncOuts at he
    refine ⟨es.map (·.getD 0),?_,?_,?_⟩
    · rw [List.length_map,(mapM_getElem? he).1]
      rfl
    · intro v hv
      obtain ⟨_ | n,h,rfl⟩ := List.mem_map.mp hv
      · exact Nat.two_pow_pos _
      obtain ⟨⟨⟨_,_⟩,j⟩,_,h⟩ := mapM_mem he _ h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,_,_,h⟩ := h
      exact sync_lt hf (half_input _ cs j) h
    · simp only [Option.all_some,List.all_eq_true]
      rintro ⟨e,v⟩ h
      have eq := mem_zip_map h
      subst v
      cases e <;> simp

#print axioms words
#print axioms sync_words

end Lachesis.Realizable
