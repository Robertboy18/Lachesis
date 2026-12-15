import Proofs.Router.Outputs
import Proofs.Router.Safety
import Proofs.Kit.Kit
import Proofs.Kit.Value.Observe
import Proofs.FA4.Output.Statement
import Proofs.Kit.LemLast

/-!
# Reading the router's final outputs

Use the same final-memory observation as FA4. Each output byte has a
single router writer. Every initial write to that byte precedes that
writer in coherence. The coherence-last writes therefore return exactly
the value the PTX stored, with the bytes in allocation order.
-/

namespace Lachesis.Router

open Front FA4.Out

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {fp : List Loc} {i addr k n off : Nat} {x : Tensor}

/-- If the router stores a register at a global address, the final
bytes at that address uniquely determine the stored word. -/
theorem Stored.last (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hs : Stored (runs t) i fp n) (hb : bytesAt ℓ addr k = some fp) (hn : n < 2^(8*k)) :
    ∀ v, Ends G fp v ↔ v = n := by
  obtain ⟨j,_,hwrite⟩ := hs
  obtain ⟨w,hw⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨fp,.write .weak n⟩) hwrite rfl
  have hp : Payload runs G w := .inr ⟨_,_,_,_,hw,hwrite⟩
  have hw' : G.Writes w := by simp [Exec.Writes,Exec.acc?,hw,Op.writes]
  have hf : G.fp w = fp := by simp [Exec.fp,hw,Ev.fp]
  have hv : G.wv w = .num n := by simp [Exec.wv,Exec.acc?,hw]
  have last := LemLast.co_last ha hw' (Exec.not_init_own hw) (by
    rintro e hwe ⟨l,hel,hwl⟩ hne hdiff
    obtain ⟨_,_,hl⟩ := mapM_mem hb l (by rwa [← hf])
    have byte : l.ByteAt none := by obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl; rfl
    have pe := payload_at (checked_barrier hd) hr he ht byte hne (.inr hwe) hel
    exact (hdiff (pe.unique hc he ht hp hwe hw' hel hwl)).elim)
  have source (e : E) (l : Loc) :
      (l ∈ fp ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e') ↔
      e = w ∧ l ∈ fp := by
    constructor
    · rintro ⟨hl,hw,hel,hco⟩
      have hu : G.In w l := by rwa [Exec.In,hf]
      exact ⟨Classical.byContradiction fun hne => hco w hw' hu (last e hw ⟨l,hel,hu⟩ hne),hl⟩
    · rintro ⟨rfl,hl⟩
      have hu : G.In e l := by rwa [Exec.In,hf]
      refine ⟨hl,hw',hu,fun z hz hzl hco => ?_⟩
      by_cases heq : z = e
      · exact ha.wf.co_irrefl _ (heq ▸ hco)
      exact ha.co_cycle hco (last z hz ⟨l,hzl,hu⟩ heq)
  have hm := mapM_getElem? hb
  have len := hm.1.trans List.length_range
  have loc {j : Nat} {l : Loc} (hj : fp[j]? = some l) : ℓ.allocLoc 1 (addr+j) = some l := by
    have hj' : j < k := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hj).1
    have h := hm.2 j
    rw [List.getElem?_range hj',hj] at h
    exact h
  have bits (l : Loc) (hl : l ∈ fp) : (G.space l).bits = 8 := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap (loc hj)
    rw [he.space]
    rfl
  obtain ⟨h,hu⟩ := Exec.returns_slice source hv (y := n) (by rwa [len]) bits (by
    intro j l hj
    rw [hf]
    refine ⟨⟨_,hj⟩,?_⟩
    intro p hp
    have eq : p = j := Nat.add_left_cancel (KLaunch.allocLoc_inj (loc hp) (loc hj))
    rw [eq])
  exact fun v => ⟨hu v,fun e => e ▸ h⟩

/-- An output field exists and has one final value. -/
def FinalValue (ℓ : KLaunch) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (x : Tensor) (k off n : Nat) : Prop :=
  ∃ fp, bytesAt ℓ (ptr ℓ x + off) k = some fp ∧ ∀ v, Ends G fp v ↔ v = n

theorem OutputStore.final (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hy : y.rs = runs y.t) (h : OutputStore y x k off n) :
    FinalValue ℓ G x k off (n%2^(8*k)) := by
  obtain ⟨fp,hb,hs⟩ := h
  rw [hy] at hs
  refine ⟨fp,hb,hs.last y.hd y.hc hr he ha ht (k := k) (addr := ptr ℓ x + off) hb ?_⟩
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

#print axioms Stored.last
#print axioms OutputStore.final

end Lachesis.Router
