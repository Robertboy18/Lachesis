import Proofs.FA4Clc.Input.Copies
import Proofs.FA4Clc.Input.Matrix
import Proofs.FA4Clc.Input.Order
import Proofs.FA4Clc.Input.Global

/-!
# Every shared operand read has an earlier fill

Pick the elected loader and the box containing the byte. The full
wait before the product requires that exact transfer to have run.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Profile Thread Point prior_reached)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ}
  {b : Batch w} {z : Block w} {j e x : E} {o : Bool} {k : Nat} {l : Loc}
  {g : Schedule Cut LocalWord Nat} (H : Execution w f tape G)

include H

theorem Touch.order (h : Touch d f G w e) (h' : Touch d f G w x)
    (hl : G.In e l) (hl' : G.In x l) (hw : G.Writes e)
    (hne : e ≠ x) (hu : ¬G.SameUnit e x) : G.Cause e x ∨ G.Cause x e := by
  cases h with
  | consume h => exact (h.read hw).elim
  | fill h =>
    cases h' with
    | fill h' => exact h.order H h' hl hl' hne hu
    | consume h' => exact h.order_mma H h' hl hl' hne

variable (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (checked : Checked d g) (hruns : (ℓ.prog d).Runs runs)

include hd hc checked hruns

theorem Consume.cover (h : Consume f G t b z o k j e) (hl : G.In e l) :
    ∃ x, Touch d f G w x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨n,hlo,hhi,rfl⟩ := h.inside _ hl
  let u := (n-b.base)/16384
  have hu : u < 2 := by unfold u; omega
  obtain ⟨t₀,home,hw⟩ := H.matrix.lane 448 (by decide)
  obtain ⟨r,⟨hc',hw',hwin⟩,-⟩ := f.unique t₀
  have he := hc'.trans home
  have hm : r.2.val/32 = 14 := hw'.trans (by rw [hw])
  have hs := (b.loader he hm hwin hu).1
  have hq := (b.engine h.home h.engine h.winner).1
  obtain ⟨_,_,lt,lt',-⟩ := Batch.bracket (f := f) h.used h.engine h.part
  have ha := prior_reached (H.site hq).1 h.payload.point.reached (Point.trans lt lt')
  have same := he.trans h.home.symm
  obtain ⟨hr,-⟩ := H.flow.hand hq rfl ha same hs rfl (Nat.lt_succ_self _)
  obtain ⟨_,x,hx,hin⟩ := H.writes hd hc checked hruns he hm hwin hu hr
    (by unfold u; omega : b.base+16384*u ≤ n) (by unfold u; omega)
  have hne : x ≠ e := by rintro rfl; exact h.read hx.writes
  rw [same] at hin
  exact ⟨x,.fill hx,hx.writes,hin,hne,hx.before_mma H h rfl le_rfl hne⟩

theorem Touch.cover (h : Touch d f G w e) (hl : G.In e l) (hr : G.Reads e) :
    ∃ x, Touch d f G w x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  cases h with
  | fill h => exact (h.no_read hr).elim
  | consume h => exact h.cover H hd hc checked hruns hl

theorem Execution.protected (coherent : ∀ e, ¬G.IsNc e)
    (source : ∀ {r x l}, FA4.Staging.Input d G r → G.In r l → G.Writes x → G.In x l → G.IsInit x)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Touch d f G w e) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine Exec.Protected.of_data H.matrix.admitted coherent classify ?_ Touch.data
    (Touch.origin H) ?_ (Touch.order H) (Touch.cover H hd hc checked hruns)
  · rintro x e h hl ⟨k,v,he⟩ hw
    obtain ⟨_,_,_,rfl⟩ := h.window hl
    simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hw
    subst k
    rw [Exec.wv,he,H.matrix.events.initial_value he]
    rfl
  intro e h hw
  apply h.writes_num hw
  intro r hr
  exact reads_num hc H.matrix.events H.matrix.admitted hr fun _ _ hx hl hr' => source hr hr' hx hl

end Lachesis.FA4Clc.Proof.Input
