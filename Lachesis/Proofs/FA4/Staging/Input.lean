import Proofs.FA4.Staging.InputOrder

/-!
# Each input byte has a writer before every use and all conflicts are ordered
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution Part)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {e x j y : E} {l : Loc} {z u : Nat} {a : Part} {b : Batch ℓ}

variable {b' : Batch ℓ} {u' n : Nat} (H : Execution d f G) (T : Trace d f)

include H T

theorem Fill.order (h : Fill d f G t b u j e) (h' : Fill d f G t' b' u' y x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.range hl hl'
  have hc := Fin.ext hc
  obtain ⟨-,hf,-,hs⟩ := Batch.overlap hlo hhi hlo' hhi'
  rcases Nat.lt_trichotomy b.phase b'.phase with hp | hp | hp
  · exact .inl (h.before_fill H T h' hc hf hp hne)
  · obtain rfl := hs hp
    obtain rfl := f.winner h.winner h'.winner hc (h.loader.trans h'.loader.symm)
    obtain ⟨-,m,h1,h2,h3,h4⟩ := h.inside.meet h'.inside hl hl'
    obtain rfl : u = u' := by omega
    obtain rfl := h.single H T h'.payload.point
    exact (hd ⟨j,h.payload.issue.1,h'.payload.issue.1⟩).elim
  · exact .inr (h'.before_fill H T h hc.symm hf.symm hp hne.symm)

theorem Fill.order_mma (h : Fill d f G t b u j e) (h' : Consume f G t' b' a z y x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.inside hl hl'
  obtain ⟨-,hf,he,_⟩ := Batch.overlap hlo hhi hlo' hhi'
  rcases le_or_gt b.phase b'.phase with hp | hp
  · exact .inl (h.before_mma H T h' (Fin.ext hc) hf hp hne)
  · exact .inr (h'.before_fill H h (Fin.ext hc.symm) he.symm hp hne.symm)

theorem Batch.writes (ht : b.i < passes ℓ t.1) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hr : f.reached t (b.load u)) (hlo : b.base+16384*u ≤ n)
    (hhi : n < b.base+16384*u+16384) :
    ∃ j x, Fill d f G t b u j x ∧ G.In x (shared t.1 n) := by
  have ho : Occurs ℓ t (f.wins t) (b.load u) (.load b.src u) :=
    occurs ht ⟨hw,hw',b.valid,hu⟩
  obtain ⟨m,r₀,hg,hp,hrec⟩ := T.at_point ho hr
  change LoadBox ℓ d t.1 b.src.idx (b.base+16384*u) b.full r₀ at hrec
  obtain ⟨src,dst,fill,v,w,rfl,hperm,hs⟩ := hrec
  have hlt := (List.getElem?_eq_some_iff.mp hg).1
  have hi : ownAt runs t m 0 0 = some (.issue .bulkMb) := by rw [ownAt,hg]; rfl
  have hmem : shared t.1 n ∈ dst ++ fill := by
    rw [hperm.mem_iff]
    exact List.mem_map.mpr ⟨n-(b.base+16384*u),List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le hlo]⟩
  rcases List.mem_append.mp hmem with hd | hf
  · obtain ⟨x,j,rd,he,hj,hrd⟩ := H.events.unit_copy (j := 1) (k := 0) (dst := dst)
      (src := src) (s := .weak) (o := .feed .src) (v := v) hg rfl rfl hi
    exact ⟨j,x,fill_copy ht hw hw' hu ⟨m,_,hlt,hp,hj⟩ (by simp [Exec.asyncOp,hj]) he
      (input_read b.src.idx_mem hrd hs) hperm, by simpa [Exec.In,Exec.fp,he] using hd⟩
  · have hfill : fill.isEmpty = false := by cases fill <;> simp_all only [List.not_mem_nil, List.isEmpty_cons]
    obtain ⟨x,j,he,hj⟩ := H.events.unit_write (j := 3) (fp := fill) (s := .weak) (n := 0)
      hg (by simp [hfill]) hi
    exact ⟨j,x,fill_zero ht hw hw' hu ⟨m,_,hlt,hp,hj⟩ (by simp [Exec.asyncOp,hj]) he hperm,
      by simpa [Exec.In,Exec.fp,he] using hf⟩

theorem Consume.cover (h : Consume f G t b a z j e) (hl : G.In e l) :
    ∃ x, Touch d f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨n,hlo,hhi,rfl⟩ := h.inside _ hl
  let u := (n-b.base)/16384
  have hu : u < 2 := by unfold u; omega
  obtain ⟨t₀,hc,hw⟩ := H.of_cta t 448 (by decide)
  obtain ⟨r,⟨hc',hw',hwin⟩,-⟩ := f.unique t₀
  have he := hc'.trans hc
  have hm : r.2.val/32 = 14 := hw'.trans (by rw [hw])
  have ht : b.i < passes ℓ r.1 := by rw [he]; exact h.tile
  have hs := (b.loader ht hm hwin hu).1
  have hq := (b.engine H h.tile h.engine h.winner).1
  obtain ⟨lt,lt',-⟩ := Batch.positions h.used h.key h.half h.part
  have ha := prior_reached (H.labels.prior hq.role) h.payload.point.reached (Point.trans lt lt')
  obtain ⟨hr,-⟩ := H.flow.hand hq rfl ha he hs rfl (Nat.lt_succ_self _)
  obtain ⟨_,x,hx,hin⟩ := b.writes H T ht hm hwin hu hr (by unfold u; omega : b.base+16384*u ≤ n)
    (by unfold u; omega)
  have hne : x ≠ e := by rintro rfl; exact h.read hx.writes
  rw [he] at hin
  exact ⟨x,.fill hx,hx.writes,hin,hne,hx.before_mma H T h he rfl le_rfl hne⟩

end Lachesis.FA4.Staging
