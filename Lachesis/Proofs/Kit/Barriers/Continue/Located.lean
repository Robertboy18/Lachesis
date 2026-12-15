import Proofs.Kit.Barriers.Continue.Products

/-! # Resolve the model's own operand and result lists in the actual CTA -/

namespace Lachesis.Flow.Barriers.Products
open Front Exec.Protocol

variable {x : Var} {d : KDecoded} {ℓ : KLaunch} {c t a m : Nat}
  {k : MmaKind} {tr : Bool} {u : Mma} {e : Env Nat Loc}

private theorem operand (h : Footprints.Holds x d ℓ) (safe : inBounds x k a tr m) :
    ∃ as, shared_operand (ℓ.env d c t) k a tr m as := by
  simp only [inBounds,Option.any_eq_true] at safe
  obtain ⟨dc,word,all⟩ := safe
  have good : ((dc.offsets k tr m).mapM ((ℓ.env d c t).locate (.sp .shared) 1)).isSome := by
    apply mapM_isSome
    intro j mem
    have valid : Footprints.fits x j 1 := List.all_eq_true.mp all _ mem
    simp only [Footprints.fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
    rw [Footprints.locate h (.inl rfl) (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)]
    rfl
  obtain ⟨ls,ok⟩ := Option.isSome_iff_exists.mp good
  exact ⟨ls,dc,word,ok⟩

private theorem left (h : u.ok) (yes : u.aTmem) :
    ∃ as, (ℓ.env d c t).span u.a u.m (u.kind.k * u.kind.bytes / 4) = some as := by
  simp only [Mma.ok,Bool.and_eq_true] at h
  have f := h.1.1.1.1.1.1.1
  simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at f
  simp [tmemLane,tmemCol,tmemCols] at f
  refine ⟨_,locate_span ℓ d c t (by omega) ?_⟩
  rw [f.1.1.1.1]
  change u.a + 8 ≤ 512
  omega

private theorem dest (h : u.ok) (nz : !u.rows.isEmpty) :
    ∃ ds, (ℓ.env d c t).mmaCells u = some ds ∧ ds ≠ [] := by
  have size : u.m = 64 ∨ u.m = 128 := by
    simp only [Mma.ok,Bool.and_eq_true] at h
    simpa using h.1.1.1.1.1.1.2
  have range : 0 < u.n ∧ u.d % 2^16 + u.n ≤ 512 := by
    simp only [Mma.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    have step := h.1.1.1.1.1.2
    have bound := h.1.2
    simp [tmemCols,tmemCol] at bound
    simp at step
    split at step <;> omega
  have hr : ∀ r ∈ u.rows, u.d / 2^16 + u.dRow r < 128 := by
    intro r mem
    have lt := List.mem_range.mp (List.mem_filter.mp mem).1
    simp only [Mma.ok,Bool.and_eq_true] at h
    have b := h.1.1.2
    rcases size with h|h <;> simp [h,Mma.dRow,tmemLane] at b lt ⊢ <;> omega
  refine ⟨_,locate_D ℓ d c t (by omega : u.d = 2^16 * (u.d/2^16) + u.d%2^16) hr range.2,?_⟩
  obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ (show u.rows ≠ [] from by simpa using nz)
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr ⟨0,List.mem_range.mpr range.1,rfl⟩⟩)

structure Located (e : Env Nat Loc) (u : Mma) (rd : List (List Loc × AsyncOperand)) (ds : List Loc) : Prop where
  legal : u.ok
  measured : (u.arith e.arch).isSome
  reads : e.mmaReads u = some rd
  cells : e.mmaCells u = some ds
  writes : ds ≠ []

theorem locate (h : Footprints.Holds x d ℓ) (test : check x ℓ.arch u) :
    ∃ rd ds, Located (ℓ.env d c t) u rd ds := by
  simp only [check,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨ok,arith⟩,nz⟩,a⟩,b⟩ := test
  obtain ⟨ds,hd,ne⟩ := dest (ℓ := ℓ) (d := d) (c := c) (t := t) ok nz
  obtain ⟨bs,hb⟩ := operand (c := c) (t := t) h b
  obtain ⟨as,ha⟩ : ∃ as, if u.aTmem then
      (ℓ.env d c t).span u.a u.m (u.kind.k*u.kind.bytes/4) = some as
      else shared_operand (ℓ.env d c t) u.kind u.a u.transA u.m as := by
    split_ifs with yes
    · exact left ok yes
    exact operand h ((Bool.or_eq_true_iff.mp a).resolve_left yes)
  refine ⟨_,_,ok,arith,mmaReads_at ?_ ha hb hd ne,hd,ne⟩
  exact KLaunch.window_one h.1 _ _ _

end Lachesis.Flow.Barriers.Products
