import Proofs.FA4.Output.Soft.Path

/-!
# Inputs held across all key blocks

The safety proof checks the setup registers at the first peel. The read-only
property along every successor in the softmax region transfers that assertion
to every visit. The scale comes from argument 9, the mask shifts from the
remaining columns of the last (first processed) key tile.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow Lachesis.FA4.Cut
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c} {inspect : Inspection}
  {x : ThreadTape d runs t} {rows : List Row} {i : Nat}

/-- A direct projection of `Checked`, so entry cannot already have visited an S load. -/
private def bounded : Inspection := fun _ a _ _ _ log =>
  if start a.t a.stage < stop a.t a.stage then log.all (·.1 < stop a.t a.stage) else true

private theorem bounds (h : Checked inspect d) : Checked bounded d := by
  simp only [Checked,List.all_eq_true,List.mem_range,Option.any_eq_true,Bool.and_eq_true] at h ⊢
  intro t ht w hw s hs i hi u hu f hf g hg x hx y hy
  obtain ⟨p,hp,he,_⟩ := h t ht w hw s hs i hi u hu f hf g hg x hx y hy
  refine ⟨p,hp,he,?_⟩
  unfold bounded
  split
  · rename_i hlt
    simpa only [List.all_eq_true,decide_eq_true_eq] using walk_before hp hlt
  · rfl

private def scaleTerm : Term := paramTerm (262144*10) 0 4

private def shiftTerm (j : Nat) : Term :=
  let hi := Term.binary (.max 32 true) km1 (.lit 0)
  let rem := Term.binary (.sub 32) (paramTerm 524288 0 4) (.binary (.shl 32) hi (.lit 7))
  .binary (.max 32 true) (.binary (.sub 32) (.lit (32*(j+1))) rem) (.lit 0)

private def bindings : List (Nat × Term) :=
  (12,scaleTerm) :: (787,.binary (.pack 32) scaleTerm scaleTerm) ::
    (List.range 4).map fun j => (813-2*j,shiftTerm j)

private def seed (d : KDecoded) (t : Nat) : Bank :=
  bank (header (setup d.body.toArray t) ⟨.peel,t,false,0,0,false⟩)

private theorem seed_ok (hd : decodeKernelText text = .ok d) {t : Nat} (ht : t < 256) :
    ∀ z ∈ bindings, (seed d t)[z.1]? = some (some z.2) := by
  have h : (decodeKernelText text).toOption.map (fun d => (List.range 256).all fun t =>
      let b := seed d t
      bindings.all fun z => b[z.1]? == some (some z.2)) = some true := by native_decide
  rw [hd] at h
  simpa only [List.all_eq_true,beq_iff_eq] using
    List.all_eq_true.mp (Option.some.inj h) t (List.mem_range.mpr ht)

private theorem fixed_ok (hd : decodeKernelText text = .ok d) :
    Tape.fixed d.body (fun p => 1175 ≤ p) (bindings.map Prod.fst) := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      Tape.fixed d.body (fun p => 1175 ≤ p) (bindings.map Prod.fst)) = some true := by native_decide
  rw [hd] at h
  exact Option.some.inj h

private theorem Visit.readonly (v : Visit b f x i) (h : Checked inspect d)
    (H : Inputs ℓ d runs f.wins) (hp : Page inspect f x rows) (hb : Matrix.Soft b t) :
    ∀ z ∈ bindings, (x.st i).regs z.1 = some (z.2.eval (Cut.env ℓ (loadedBase x) t.1 0 0)) := by
  have ht : t.2.val < 256 := by have := hb.group; have := b.hg; omega
  have hi : i < (runs t).length := lt_of_le_of_lt (Nat.le_add_right _ _) v.before
  have hpc : 1175 ≤ (x.st i).pc := by
    rw [location hp hi,show f.pos t i = _ by simpa using v.atPos 0 (by omega)]
    change 1175 ≤ first (b.z == 0)
    cases (b.z == 0) <;> decide
  obtain ⟨p,⟨_,_,_,he⟩,_,_,hx,_,hend⟩ := Slice.interval (bounds h) H x (Slice.first_valid _ _ _)
    (fun _ => rfl) (Slice.ready_zero H.decode H.contract x (f.wins t))
  have hl : p.log.length ≤ i := by
    by_contra! hlt
    have heq := List.getElem?_eq_getElem hlt
    generalize p.log[i] = z at heq
    obtain ⟨q,c⟩ := z
    have hf := (hx.atPC heq (by simpa using x.live_of_lt hi)).1
    rw [Nat.zero_add] at hf
    have ha : p.log.all (·.1 < 1175) := by
      simpa [bounded,start,stop,cuts,Slice.first,Slice.frame,Slice.stage,ht] using he
    have hu := List.all_eq_true.mp ha _ (List.mem_of_getElem? heq)
    simp only [decide_eq_true_eq] at hu
    omega
  have ht' : t.2.val < 480 := by omega
  have ho : 0 < passes ℓ t.1 := by rw [hb.cta]; exact Nat.zero_lt_of_lt b.ht
  simp only [Slice.AtEnd,Slice.first, Nat.zero_le,↓reduceIte,Nat.zero_add] at hend
  obtain ⟨hs,hr⟩ := hend (x.live_of_lt (lt_of_le_of_lt hl hi))
  have hs' : (x.st p.log.length).pc = 1175 := by
    simpa [Slice.next,Slice.frame,Slice.stage,start,cuts,ht,ht',Nat.ne_of_gt ho] using hs
  have hr' : Flow.Holds (Cut.env ℓ (loadedBase x) t.1 0 0) (seed d t.2) (x.st p.log.length) := by
    simp only [Slice.next,Slice.frame,Slice.stage,Slice.word,ht',↓reduceIte,
      show ¬ passes ℓ t.1 < 1 by omega, Nat.sub_self,Nat.zero_mul,Nat.zero_add,
      Nat.zero_mod] at hr
    exact hr
  have hu := (x.preserves (fixed_ok H.decode) hl hi (by simp [hs'])).2
  intro z hz
  obtain ⟨n,hn,hf⟩ := hr' (seed_ok H.decode ht z hz)
  rw [hu _ (List.mem_map.mpr ⟨z,hz,rfl⟩),hn,fits_term.mp hf]

/-- Both mask computations clamp a signed difference to a shift count. -/
theorem nonnegative_max (x : Nat) :
    (AluOp.max 32 true).apply [x,0] = (toInt 32 x).toNat := by
  change (if decide (toInt 32 x < toInt 32 0) then 0%2^32 else x%2^32) = _
  rw [show toInt 32 0 = 0 from rfl]
  by_cases hx : toInt 32 x < 0
  · rw [decide_eq_true hx]
    exact (Int.toNat_of_nonpos hx.le).symm
  rw [decide_eq_false hx]
  change x%2^32 = _
  unfold toInt at hx ⊢
  split at hx <;> split <;> omega

private theorem truncate {u v : Nat} (hu : u ≤ 2^24) (hv : v ≤ 128) :
    (AluOp.max 32 true).apply [(AluOp.sub 32).apply [u,v],0] = u-v := by
  rw [nonnegative_max]
  change (toInt 32 (ofInt 32 ((u : Int)-v))).toNat = _
  rw [signed_word (by omega)]
  omega

private theorem shift {j : Nat} (hj : j < 4) {base c : Nat}
    (hn : 1 ≤ arg ℓ 1 0 4 ∧ arg ℓ 1 0 4 ≤ 2^20) (hc : (keys ℓ : Int) = keyBlocks ℓ) :
    (shiftTerm j).eval (Cut.env ℓ base c 0 0) =
    32*(j+1) - (arg ℓ 1 0 4 - 128*(keys ℓ-1)) := by
  have hsize : (keys ℓ : Int) = ((arg ℓ 1 0 4 : Int)+127)/128 := by
    rw [hc,keyBlocks]
    unfold toInt
    split <;> omega
  let hi := Term.binary (.max 32 true) km1 (.lit 0)
  have hd : hi.eval (Cut.env ℓ base c 0 0) = keys ℓ - 1 := by
    change (AluOp.max 32 true).apply [((ofInt 32 (keyBlocks ℓ) + 4294967295) % 2^32),0] = _
    have he : (ofInt 32 (keyBlocks ℓ) + 4294967295) % 2^32 =
        (AluOp.sub 32).apply [keys ℓ,1] := by
      rw [AluOp.apply,← hc]
      unfold ofInt
      omega
    rw [he,truncate (keys_range ℓ).2 (by decide)]
  have he : (Term.binary (.shl 32) hi (.lit 7)).eval (Cut.env ℓ base c 0 0) = 128*(keys ℓ-1) := by
    rw [Term.eval,hd]
    change ((keys ℓ - 1) <<< 7) % 2^32 = _
    rw [Nat.shiftLeft_eq]
    omega
  have hr : (Term.binary (.sub 32) (paramTerm 524288 0 4) (.binary (.shl 32) hi (.lit 7))).eval
      (Cut.env ℓ base c 0 0) = arg ℓ 1 0 4 - 128*(keys ℓ-1) := by
    rw [Term.eval,he,Cut.env,eval_param]
    change ofInt 32 ((arg ℓ 1 0 4 : Int) - ↑(128*(keys ℓ-1))) = _
    unfold ofInt
    omega
  rw [shiftTerm,Term.eval,Term.eval,Term.eval,hr]
  exact truncate (by change 32*(j+1) ≤ 2^24; omega) (by omega)

structure Setup (x : ThreadTape d runs t) (i : Nat) : Prop where
  scale : (x.st i).regs 12 = some (arg ℓ 9 0 4)
  pack : (x.st i).regs 787 = some (cat 32 (arg ℓ 9 0 4) (arg ℓ 9 0 4))
  mask : ∀ j < 4, (x.st i).regs (813-2*j) = some (32*(j+1) - (arg ℓ 1 0 4 - 128*(keys ℓ-1)))

theorem Visit.setup (v : Visit b f x i) (h : Checked inspect d)
    (H : Inputs ℓ d runs f.wins) (hp : Page inspect f x rows) (hb : Matrix.Soft b t)
    (hn : 1 ≤ arg ℓ 1 0 4 ∧ arg ℓ 1 0 4 ≤ 2^20) (hc : (keys ℓ : Int) = keyBlocks ℓ) :
    Setup x i := by
  have hr := v.readonly h H hp hb
  constructor
  · have hs := hr (12,scaleTerm) (by simp [bindings])
    simp only [scaleTerm,Cut.env,eval_param] at hs
    exact hs
  · have hs := hr (787,.binary (.pack 32) scaleTerm scaleTerm) (by simp [bindings])
    simp only [scaleTerm,Cut.env,Term.eval,eval_param] at hs
    exact hs
  · intro j hj
    have hs := hr (813-2*j,shiftTerm j) (by simp [bindings]; exact .inr (.inr ⟨j,hj,rfl,rfl⟩))
    rwa [shift hj hn hc] at hs

end Lachesis.FA4.Out.Softmax
