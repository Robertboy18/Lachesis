import Proofs.FA4.Output.Correction.Branch

/-!
# The dynamic correction interval

The matching factor read and release lie in one key iteration. In
between, only the ballot branch can change control flow. In its skipped
case there is no visit to an intermediate store. Otherwise the arithmetic
and tensor operations form one register segment from the original load.
-/

namespace Lachesis.FA4.Out.Rescale

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {i j k c dst a : Nat} {u : Thread ℓ} {b : Block ℓ c} {op : LaneOp}
  {x : ThreadTape d runs u} {addr : Src Reg} {inspect : Cut.Inspection} {rows : List Cut.Row}

private theorem slot (b : Block ℓ c) (ho : op = .rescaleLd ∨ op = .rescaleSt) (hk : k < 8) :
    5 ≤ offset op b.g k ∧ offset op b.g k < width b.g ∧
      b.lane op k = b.afterKey (start b.g + offset op b.g k) := by
  have := b.hg
  rcases ho with rfl | rfl <;>
    simp [Block.lane,Block.afterKey,Lane.site,Lane.pc,offset,width,start,Stats.Request.pc]
  all_goals first | omega | split_ifs <;> omega

/-- No row in this interval can belong to another visit. -/
theorem _root_.Lachesis.FA4.Matrix.Block.between {lo hiPC : Nat} (hp : Cut.Page inspect f x rows)
    (hj : j < (runs u).length) (hi : f.pos u i = b.afterKey lo)
    (he : f.pos u j = b.afterKey hiPC) (hl : i ≤ k) (hu : k ≤ j) :
    f.pos u k = b.afterKey (x.st k).pc := by
  rw [Softmax.location hp (lt_of_le_of_lt hu hj)]
  rcases hl.eq_or_lt with rfl | hl
  · rw [hi]; rfl
  rcases hu.eq_or_lt with rfl | hu
  · rw [he]; rfl
  have h₁ := f.mono (lt_trans hu hj) hl
  have h₂ := f.mono hj hu
  rw [hi] at h₁
  rw [he] at h₂
  change Point.Lt _ _ at h₁ h₂
  generalize f.pos u k = p at *
  cases p
  simp only [Point.Lt,Point.mk.injEq,Block.afterKey,and_true] at h₁ h₂ ⊢
  omega

theorem path (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 < keys ℓ)
    (hp : Cut.Page inspect f x rows) (hi : i < (runs u).length)
    (hpos : f.pos u i = b.afterKey (start b.g))
    (hl : d.body[start b.g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (x.st (i+1)).regs dst = some a)
    (hw : a < 2^32) (hf : (f32.ex false a).fin = true) (hu : val f32 a ≤ 1) :
    (a = 0x3f800000 ∧ ∀ k < 8, ¬f.reached u (b.lane .rescaleSt k)) ∨
    Origin.Segment x i (code d b.g) ∧
      ∀ op, op = .rescaleLd ∨ op = .rescaleSt → ∀ k < 8,
        i+offset op b.g k < (runs u).length ∧ f.pos u (i+offset op b.g k) = b.lane op k := by
  obtain ⟨j,hj,hend⟩ := H.reached (H.matrix.labels.prior (ht.releaseO b).role)
  have he : f.pos u j = b.afterKey (target b.g + 1) := by
    rw [hend,Block.releaseO,ite_eq_right hz.ne]
    congr 1
    simp [target,width,start,offset,Stats.Request.pc,Lane.pc]
    omega
  have hij : i < j := by
    apply (f.lt hi hj).mp
    rw [hpos,he]
    exact .inr ⟨rfl,.inr ⟨rfl,by simp [Block.afterKey,target]; omega⟩⟩
  obtain ⟨h₅,hpre,choice⟩ := branch H b.hg (hp.exit (H.exits u)).1 hij hj
    (by rw [Softmax.location hp hi,hpos]; rfl)
    (by rw [Softmax.location hp hj,he]; rfl) hl hs hw hf hu
  rcases choice with ⟨ha,skip⟩|⟨taken,straight⟩
  · left
    refine ⟨ha,?_⟩
    rintro k hk ⟨v,hv,pv⟩
    obtain ⟨lo,lt,eq⟩ := slot b (.inr rfl) hk
    rw [eq] at pv
    have hv' : i < v := by
      apply (f.lt hi hv).mp
      rw [hpos,pv]
      exact .inr ⟨rfl,.inr ⟨rfl,by simp only [Block.afterKey]; omega⟩⟩
    have hv'' : v < i+5 := by
      apply (f.lt hv (lt_of_le_of_lt h₅ hj)).mp
      rw [pv,Block.between hp hj hpos he (by omega) h₅,skip]
      exact .inr ⟨rfl,.inr ⟨rfl,by simp only [Block.afterKey,target]; omega⟩⟩
    have hp' := hpre (v-i) (by omega)
    rw [Nat.add_sub_of_le hv'.le,Softmax.location hp hv,pv] at hp'
    simp only [Block.afterKey] at hp'
    omega
  right
  have hx : i+5 < j := h₅.lt_of_ne (by
    intro e
    rw [e,Softmax.location hp hj,he] at taken
    simp only [Block.afterKey,target] at taken
    have := wide b.hg
    omega)
  obtain ⟨hle,hpc,-⟩ := x.span (a := start b.g+5) (n := width b.g-5) straight hx hj taken
    (fun k hk => by rw [Softmax.location hp hj,he]; simp only [Block.afterKey,target]; omega)
  have atPc (k : Nat) (hk : k ≤ width b.g) : (x.st (i+k)).pc = start b.g + k := by
    rcases lt_or_ge k 5 with h|h
    · exact hpre k h
    simpa only [Nat.add_assoc,Nat.add_sub_of_le h] using hpc (k-5) (by omega)
  refine ⟨⟨x.live_of_lt ?_,?_⟩,?_⟩
  · have := List.length_take_le (width b.g) (d.body.drop (start b.g))
    unfold code
    omega
  · intro k z hz
    have hk := (List.getElem?_eq_some_iff.mp hz).1
    simp only [code,List.length_take] at hk
    rw [atPc k (by omega)]
    rwa [code,List.getElem?_take_of_lt (by omega : k < width b.g),List.getElem?_drop] at hz
  · intro op ho k hk
    obtain ⟨-,hlt,eq⟩ := slot b ho hk
    exact ⟨by omega,by rw [Block.between hp hj hpos he (by omega) (by omega),atPc _ hlt.le,eq]⟩

#print axioms Block.between
#print axioms path

end Lachesis.FA4.Out.Rescale
