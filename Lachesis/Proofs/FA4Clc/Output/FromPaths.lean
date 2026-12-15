import Proofs.FA4Clc.Paths.Visits
import Proofs.FA4Clc.Output.Protected

/-!
# Locating the output stores in the execution profile

The optional vector stores follow a recorded reuse wait. In the output
warp the tensor stores are recorded even on lanes that do not issue one.
A recorded point in either range belongs to the last row of a tile.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers
open FA4 (Point Thread Profile)
open Paths (listed rowAt recorder)

private theorem anchors : recorder.keep 5873 ∧ recorder.keep 249 := by native_decide

private theorem tail_rows :
    ∀ (t : Fin 512) (won : Bool), ∀ r ∈ Paths.rows, ∀ k ∈ r.pcs t won,
      (t.val/128 = 2 ∧ 5873 ≤ k ∧ k ≤ 6566 ∨ t.val/32 = 13 ∧ 249 ≤ k ∧ k ≤ 259) →
        (r matches .tail _) := by native_decide

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {p : Point} {won : Bool}
  {t i k pc : Nat} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {s : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}

private theorem ending (lt : t < 512)
    (loc : listed w t won { p with pc := k })
    (where_ : t/128 = 2 ∧ 5873 ≤ k ∧ k ≤ 6566 ∨ t/32 = 13 ∧ 249 ≤ k ∧ k ≤ 259) :
    ∃ i, i ≤ w.stream.extra ∧ p = tail w i p.pc := by
  obtain ⟨_|j,z,x⟩ := p
  · have bad := tail_rows ⟨t,lt⟩ won .initial List.mem_cons_self k loc.2 where_
    contradiction
  obtain ⟨valid,mem⟩ := loc
  have last := tail_rows ⟨t,lt⟩ won _ (Paths.valid_rows valid) k mem where_
  have bound : j ≤ w.stream.extra := by
    by_contra no
    simp [rowAt,no] at last
  have past : w.extra j < z := by
    by_contra no
    have hz := Nat.le_of_not_gt no
    by_cases zero : z = 0 <;> simp [rowAt,bound,hz,zero] at last
  have le : z ≤ w.extra j + 1 := (valid.resolve_right (by omega)).2
  have eq : z = 1+w.extra j := by omega
  exact ⟨j,bound,by rw [eq]; rfl⟩

private theorem extra (hi : i ≤ w.stream.extra)
    (site : t/128 = 2 ∧ pc ∈ [6212,6566] ∨ t/32 = 13 ∧ pc ∈ [253,260,261,262,265,266]) :
    listed w t won (tail w i pc) := by
  have row : rowAt w i (1+w.extra i) = .tail (decide (w.extra i ≤ w.masks i)) := by
    simp [rowAt,hi,show 1+w.extra i ≠ 0 by omega,show ¬1+w.extra i ≤ w.extra i by omega]
  refine ⟨.inl ⟨hi,by omega⟩,?_⟩
  rw [row,Paths.Row.pcs,List.mem_mergeSort,List.mem_append]
  right
  rcases site with ⟨group,key⟩|⟨warp,key⟩
  · have lo : ¬t/32 < 8 := by omega
    have high : t/32 < 12 := by omega
    simp [Paths.Row.extra,lo,high] at key ⊢
    omega
  simp [Paths.Row.extra,warp] at key ⊢
  omega

theorem chart (H : Paths.ProfileOf tape win v f) (block : ℓ.block = (512,1,1))
    (same : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) : Chart w d f := by
  refine ⟨fun site => H.earlier same site.1 (Paths.listed_sync site.2.1),
    fun home hi site => H.earlier same home (extra hi site),?_⟩
  intro u n home hit
  dsimp only
  intro site
  have lt : u.2.val < 512 := by simpa [KLaunch.nthreads,block,PTX.vol] using u.2.isLt
  rcases site with ⟨group,lo,high⟩|⟨warp,pc⟩
  · obtain ⟨j,a,b,mem⟩ := H.anchor same home hit anchors.1 lo
    exact ending (p := f.pos u n) lt mem (.inl ⟨group,a,b.trans high⟩)
  have bound : 249 ≤ (f.pos u n).pc ∧ (f.pos u n).pc ≤ 259 := by
    simp [stores] at pc
    omega
  obtain ⟨j,a,b,mem⟩ := H.anchor same home hit anchors.2 bound.1
  exact ending (p := f.pos u n) lt mem (.inr ⟨warp,a,b.trans bound.2⟩)

#print axioms chart
end Lachesis.FA4Clc.Proof.Output
