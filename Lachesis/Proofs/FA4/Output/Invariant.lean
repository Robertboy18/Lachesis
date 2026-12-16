import Proofs.FA4.Output.Block.Stream
import Proofs.FA4.Output.Read
import Proofs.FA4.Output.Factor
import Proofs.FA4.Output.Carry
import Proofs.FA4.Output.Maximum
import Proofs.FA4.Flow.Checked

/-!
# A row at one key block

The boundary for O is the first PV instruction's incoming C. The running
statistics have entry and exit words on the same softmax tape. The factor
used in the sum also travels to the correction lane. All score and P
columns are indexed within the block. A block index is the safety proof's
`Matrix.Block`, in visit order, including the peeled block.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.FA4.Matrix (Block Soft)
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t} {rows : List Cut.Row}

structure Invariant (b : Block ℓ c) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (x : ThreadTape d runs t) (s : Row) : Prop where
  lane : Soft b t
  scores : ScoreRow d b t f G s.S
  softmax : ∃ i w, Softmax.Visit b f x i ∧
    Softmax.Computed b f x i s.S s.old s.prev s.m s.factor s.offset s.sum w s.P32
  factor : Factor d f lane s.factor
  accumulator : AccInput f G b (t.2.val%128) s.O

variable {s s' : Row}

theorem History.invariant (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) (hb : Soft b t) :
    ∃ s, Invariant b f G x s := by
  have hd := H.book.input.decode
  obtain ⟨S,hs⟩ := H.scores hv hb
  obtain ⟨i,v⟩ := Softmax.visit hd H.matrix.matrix hp (H.exits t) hb
  have setup := v.setup (Cut.checked hd) H.book.input hp hb hv.keys hv.keyCount
  obtain ⟨old,prev,m,a,n,sum,w,P,h⟩ :=
    v.softmax setup (hs.inputs H) hd hp (H.exits t) hb H.matrix.labels
  obtain ⟨_,ht⟩ := H.matrix.engine hb.cta
  obtain ⟨O,hO⟩ := H.acc_input b ht (Nat.mod_lt t.2.val (by decide : 0 < 128))
  exact ⟨⟨old,prev,S,m,a,n,P,sum,O⟩,hb,hs,⟨i,w,v,h⟩,H.factor hb v h,hO⟩

namespace Invariant

/-- Each P has the declared width, including the integer exponent splice. -/
theorem p32_lt (h : Invariant b f G x s) {k : Nat} (hk : k < 128) : s.P32 k < 2^32 := by
  obtain ⟨_,_,-,hc⟩ := h.softmax
  have hw := (hc.p32 (k/2) (by omega)).1.width
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · simpa only [show 2*(k/2) = k by omega] using hw.1
  · simpa only [show 2*(k/2)+1 = k by omega] using hw.2

/-- The next block sees these exact exit words. Both visits live on the
same tape, even across an election or a data-dependent branch. -/
theorem next (h : Invariant b f G x s) (hz : b.z+1 < keys ℓ)
    (h' : Invariant (b.next hz) f G x s') (H : History d f G)
    {inspect : Cut.Inspection} (hp : Cut.Page inspect f x rows) :
    s'.old = s.m ∧ s'.prev = s.sum := by
  obtain ⟨_,_,-,he⟩ := h.softmax
  obtain ⟨_,_,v',he'⟩ := h'.softmax
  have ha := he.exit.next hz v' H.book.input.decode hp h.lane H.matrix.labels
  have hb := he'.entry
  simp only [Softmax.Entry,Block.next,Nat.succ_ne_zero,↓reduceIte] at ha hb
  exact ⟨Option.some.inj (hb.1.symm.trans ha.1),Option.some.inj (hb.2.symm.trans ha.2)⟩

/-- The first visit has the identity inputs to the reductions, with an
unmasked computed maximum. The O row is logical +0 because the PV
instruction has accumulation disabled. -/
theorem base (h : Invariant b f G x s) (hv : TileInputs ℓ d) (hz : b.z = 0) :
    s.old = 0xff800000 ∧ s.prev = 0 ∧ s.factor = 0x3f800000 ∧ (∀ col < 128, s.O col = 0) ∧
    (∃ k < 128, 128*(keys ℓ-1)+k < seqK ℓ ∧ s.m = s.S k) ∧
    (∀ k < 128, 128*(keys ℓ-1)+k < seqK ℓ → val f32 (s.S k) ≤ val f32 s.m) := by
  obtain ⟨_,_,-,he⟩ := h.softmax
  have ha := he.entry
  have hf := h.factor
  rw [Softmax.Entry,ite_eq_left hz] at ha
  rw [Factor,dite_eq_left hz] at hf
  refine ⟨ha.1,ha.2,hf,h.accumulator.zero hz,?_⟩
  obtain ⟨-,hs,hb,-⟩ := he.center.saved (Softmax.TileMask hv.toTileShape b _) (Softmax.active hv.toTileShape b) (fun _ => h.scores.words) (fun e => (e hz).elim)
  simpa [hz] using And.intro hs hb

/-- Every running maximum is an actual unmasked D15 word of this row,
from this visit or an earlier visit of the same tile. The intervening
blocks need not update it. -/
theorem maximum (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) :
    (s.m < 2^32 ∧ (f32.ex false s.m).fin = true) ∧
    ∃ a : Block ℓ c, a.tile = b.tile ∧ a.g = b.g ∧ a.z ≤ b.z ∧
      ∃ k < 128, 128*(keys ℓ-1-a.z)+k < seqK ℓ ∧ scoreBits d a (t.2.val%128) k 8 = some s.m := by
  induction zEq : b.z generalizing b s with
  | zero =>
    obtain ⟨_,_,_,_,⟨k,hk,hl,hs⟩,_⟩ := h.base hv zEq
    rw [hs]
    exact ⟨h.scores.words hk,b,rfl,rfl,by omega,k,hk,by simpa [zEq] using hl,(h.scores.dot k hk).1⟩
  | succ z ih =>
    have hz : z+1 < keys ℓ := zEq ▸ b.hz
    let a : Block ℓ c := {b with z := z, hz := by omega}
    have e : a.next hz = b := by simp [a,Block.next,← zEq]
    obtain ⟨r,g⟩ := H.invariant hv hp (show Soft a t from ⟨h.lane.cta,h.lane.group⟩)
    have he := (g.next (s' := s) hz (by rw [e]; exact h) H hp).1
    obtain ⟨hr,orig⟩ := ih g rfl
    obtain ⟨_,_,-,step⟩ := h.softmax
    have saved := step.center.saved (Softmax.TileMask hv.toTileShape b _) (Softmax.active hv.toTileShape b) (fun _ => h.scores.words) (fun _ => he.symm ▸ hr)
    rcases saved.2.1 with ⟨-,hm⟩ | ⟨k,hk,hl,hs⟩
    · obtain ⟨p,ht,hg,hz',hs⟩ := orig
      rw [hm,he]
      exact ⟨hr,p,ht,hg,by omega,hs⟩
    · rw [hs]
      exact ⟨h.scores.words hk,b,rfl,rfl,by omega,k,hk,hl,(h.scores.dot k hk).1⟩

#print axioms p32_lt
#print axioms maximum

#print axioms next
#print axioms base

end Invariant

#print axioms History.invariant

end Lachesis.FA4.Out
