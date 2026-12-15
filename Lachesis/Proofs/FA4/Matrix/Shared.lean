import Proofs.FA4.Matrix.Touch

/-!
# The Q, K and V reads as seen by the copy protocol

Each non-cell location of a matrix access lies in one of the two Q tiles or the K/V ring slot of that exact product, never in the surrounding barriers or scratch data.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {w : Bool} {e i : E} {l : Loc} {c : Nat} {x : Mma}

theorem multiplyAt.site (h : multiplyAt ℓ t w p) :
    ∃ u z a, u < passes ℓ t.1 ∧ z < keys ℓ ∧ a.half < 2 ∧ a.j < 8 ∧
      p = Part.site a (keys ℓ) u z := by
  obtain ⟨ht,-,-,ho,hg,hj,hz,hp⟩ := h
  exact ⟨p.outer-1, key p, Part.ofPC p.pc, by omega,hz,hg,hj,hp⟩

theorem transferAt.site (h : transferAt ℓ t p) :
    ∃ u z a, u < passes ℓ t.1 ∧ Lane.valid a (keys ℓ) t.2 z ∧
      p = Lane.site a u z ∧ Lane.ofPC t.2 p.pc = a := by
  obtain ⟨ht,ho,hv,hp⟩ := h
  exact ⟨p.outer-1,laneKey p,Lane.ofPC t.2 p.pc,by omega,hv,hp,rfl⟩

theorem reads_mem {fp : List Loc} {o : AsyncOperand} (h : (fp,o) ∈ reads c x) :
    (fp = left c x ∧ o = (if x.aTmem then .tmem else .src)) ∨
    (fp = right c x ∧ o = .src) ∨ (x.accumulate = true ∧ fp = dest c x ∧ o = .acc) := by
  cases ha : x.accumulate <;> simp [reads,inputFP,ha] at h ⊢ <;> exact h

theorem dest_mem (h : l ∈ dest c x) : ∃ r k, l = .cell c r k := by
  obtain ⟨r,-,k,-,he⟩ := mem_rectangle.mp h
  exact ⟨_,_,he⟩

theorem Touch.shared (h : Touch f G t p i e) (hl : G.In e l)
    (hs : ∀ c r k, l ≠ .cell c r k) :
    t.2.val/32 = 12 ∧ f.wins t ∧
    ∃ u z, ∃ a : Part, ∃ fp v base, u < passes ℓ t.1 ∧ z < keys ℓ ∧ a.half < 2 ∧ a.j < 8 ∧
      p = a.site (keys ℓ) u z ∧ G.asyncOp i = some (mmaIssue (product (keys ℓ) p)) ∧
      G.ev e = .unit i ⟨fp,.read .weak (.feed .src) v⟩ ∧
      ((a.isPV = false ∧ base = qBase a.half) ∨ base = kvBase (a.slot (keys ℓ) u z)) ∧
      ∀ y ∈ fp, ∃ n, base ≤ n ∧ n < base+32768 ∧ y = FA4.shared t.1 n := by
  obtain ⟨b,he,hb⟩ := h.2
  simp only [Exec.In,Exec.fp,he] at hl
  rcases hb with ⟨hm,hi,hb⟩ | ⟨-,-,j,-,hb⟩
  · obtain ⟨u,z,a,hu,hz,hg,hj,hp⟩ := hm.site
    refine ⟨hm.2.1, hm.2.2.1, u,z,a,?_⟩
    rcases hb with ⟨fp,o,v,hfo,rfl⟩ | ⟨_,rfl⟩
    · rcases reads_mem hfo with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨-,rfl,rfl⟩
      · cases hpv : a.isPV with
        | false =>
          have ht : (product (keys ℓ) p).aTmem = false ∧
              (product (keys ℓ) p).a = kMajor (qBase a.half) a.j := by
            rw [hp,product_at hg hj]
            simp [Part.op,hpv,qk]
          rw [ht.1,ite_eq_right (by decide : ¬false = true)] at he
          refine ⟨_,_,qBase a.half,hu,hz,hg,hj,hp,hi,he,.inl ⟨rfl,rfl⟩,?_⟩
          unfold left
          rw [ht.1,ht.2,ite_eq_right (by decide : ¬false = true)]
          exact fun _ hy => inTile.mem (q_in_tile hg hj) hy
        | true =>
          have ht : (product (keys ℓ) p).aTmem = true := by
            rw [hp,product_at hg hj]
            simp [Part.op,hpv,pv]
          change l ∈ left t.1 (product (keys ℓ) p) at hl
          rw [left,ht,ite_eq_left rfl] at hl
          obtain ⟨r,-,k,-,he⟩ := mem_rectangle.mp hl
          exact absurd he (hs _ _ _)
      · refine ⟨_,_,kvBase (a.slot (keys ℓ) u z),hu,hz,hg,hj,hp,hi,he,.inr rfl,?_⟩
        rw [hp,product_at hg hj]
        unfold Part.op
        split
        · exact fun _ hy => inTile.mem (v_in_tile (a.slot_lt _ _ _) hj) hy
        · exact fun _ hy => inTile.mem (k_in_tile (a.slot_lt _ _ _) hj) hy
      · obtain ⟨_,_,he⟩ := dest_mem hl
        exact absurd he (hs _ _ _)
    · obtain ⟨_,_,he⟩ := dest_mem hl
      exact absurd he (hs _ _ _)
  · split at hb <;> obtain ⟨_,rfl⟩ := hb <;> exact absurd (List.mem_singleton.mp hl) (hs _ _ _)

end Lachesis.FA4.Matrix
