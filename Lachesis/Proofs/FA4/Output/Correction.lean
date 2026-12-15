import Proofs.FA4.Output.Correction.Path
import Proofs.FA4.Output.Correction.Load
import Proofs.FA4.Output.Correction.Carry
import Proofs.Kit.Value.Registers.Lane

/-!
# O between successive PV reductions

The correction lane reads the same factor as the softmax row used.
A skipped warp carries the old product unchanged. An executing warp
replaces each word with its lane of a packed multiplication, including
for a unit factor if some other lane requested correction.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i j k dst a row col w n : Nat} {b : Block ℓ c} {s s' : Row}
  {t u : Thread ℓ} {x : ThreadTape d runs t} {y : ThreadTape d runs u}
  {addr : Src Reg} {O : Nat → Nat}

namespace Rescale

private theorem word (H : History d f G) (ht : Matrix.Correction c u)
    (hrw : u.2.val%128 = row) (hz : b.z+1 < keys ℓ)
    (hj : j < 8) (hk : k < 16) (hw : AccWord f G b true 7 row (16*j+k) w)
    (hp : f.pos u (i+offset .rescaleLd b.g j) = b.lane .rescaleLd j)
    (hs : (y.st (i+1)).regs dst = some a) (ha : a < 2^32)
    (hg : Origin.Gives y i (scaled b.g j k (.source 1 (.reg dst))) n) :
    (Softmax.single .mul).gives [w,a] n := by
  unfold scaled Softmax.pair Softmax.packed at hg
  obtain ⟨v,z,hv,hz',hmul⟩ := hg.binary_lane (show k%2 < 2 by omega)
  rw [ite_self] at hz'
  obtain rfl : z = a := Option.some.inj ((Origin.gives_source.mp hz').symm.trans hs)
  have htensor : Origin.Gives y i (.tensor (offset .rescaleLd b.g j) k) v := by
    split at hv
    · rwa [show 2*(k/2) = k by omega] at hv
    · rwa [show 2*(k/2)+1 = k by omega] at hv
  obtain ⟨rfl,hw'⟩ := H.output_load ht hrw (.inl ⟨rfl,hz⟩) hj hk hw hp htensor
  rw [Nat.mod_eq_of_lt hw',Nat.mod_eq_of_lt ha] at hmul
  exact hmul

private theorem applied (H : History d f G) (ht : Matrix.Correction c u)
    (hrw : u.2.val%128 = row) (hz : b.z+1 < keys ℓ)
    (ho : AccInput f G (b.next hz) row O)
    (hl : d.body[start b.g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (y.st (i+1)).regs dst = some a) (ha : a < 2^32)
    (seg : Origin.Segment y i (code d b.g))
    (atPos : ∀ op, op = .rescaleLd ∨ op = .rescaleSt → ∀ k < 8,
      i+offset op b.g k < (runs u).length ∧ f.pos u (i+offset op b.g k) = b.lane op k)
    (hj : j < 8) (hk : k < 16) (hw : AccWord f G b true 7 row (16*j+k) w) :
    (Softmax.single .mul).gives [w,a] (O (16*j+k)) := by
  have pSt := atPos .rescaleSt (.inr rfl) j hj
  have hv : Lane.valid ⟨.rescaleSt,b.g,j⟩ (keys ℓ) u.2 b.z := ⟨b.hz,b.hg,ht.group,hj,hz⟩
  obtain ⟨hm,hc,hn,hst⟩ := History.output_layout (b := b) ht rfl hv
  have hr := List.getElem?_eq_getElem pSt.1
  obtain ⟨q,e,z,ub,ev,te,iss⟩ := H.lane_write hm hst (by rwa [hn] : k < _) hr pSt.2
  obtain ⟨n,hg,eq⟩ := seg.tc_store (store H.book.input.decode b.hg hl hj hk) hr ub
  have hmul := word H ht hrw hz hj hk hw (atPos .rescaleLd (.inl rfl) j hj).2 hs ha hg
  have hlt := AluOp.gives_f32_lt hmul
  rw [Nat.mod_eq_of_lt hlt] at eq
  subst z
  rw [hc,ht.cta,hrw,Nat.add_assoc] at ev
  have he : G.Writes e := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
  have mv : Move f G u q e b j .rescaleSt row (baseCol true b.g+(16*j+k)) := by
    refine ⟨ht.cta,hrw,hv,hm,te.1,⟨te.issued,iss⟩,te.writes_none he,?_⟩
    simp [Lane.col,Lane.n,baseCol]; omega
  have fp : (G.fp e)[0]? = some (.cell c row (baseCol true b.g+(16*j+k))) := by
    rw [Exec.fp,ev]; rfl
  have vp : (G.wv e).part 32 0 = some n := by
    simp [Exec.wv,Exec.acc?,ev,Val.part,bits,Nat.mod_eq_of_lt hlt,-Nat.reducePow]
  rw [H.carry hz (hrw ▸ Nat.mod_lt _ (by decide : 0 < 128))
    (by omega) ho te he fp vp (.inr ⟨j,mv⟩)]
  exact hmul

end Rescale

theorem Invariant.rescale (h : Invariant b f G x s) (hz : b.z+1 < keys ℓ)
    (h' : Invariant (b.next hz) f G x s') (H : History d f G)
    (hf : (f32.ex false s'.factor).fin = true) (hu : val f32 s'.factor ≤ 1)
    (hc : col < 128) (hw : AccWord f G b true 7 (t.2.val%128) col w) :
    (s'.factor = 0x3f800000 ∧ s'.O col = w) ∨
      (Softmax.single .mul).gives [w,s'.factor] (s'.O col) := by
  obtain ⟨_,_,-,soft⟩ := h'.softmax
  have ha := soft.center.width
  have fact := h'.factor
  rw [Factor,dite_eq_right (show (b.next hz).z ≠ 0 from Nat.succ_ne_zero _)] at fact
  obtain ⟨_,_,u,i,dst,addr,-,hr,hct,-,-,-,hi,hpos,hl,hs⟩ := fact
  obtain ⟨y,_,page⟩ := H.book.pages u
  have he : u.2.val = 256+t.2.val%128 := hr.uses.2
  have ht : Matrix.Correction c u := ⟨(congrArg Fin.val hct.symm).trans h.lane.cta,by omega⟩
  have hrw : u.2.val%128 = t.2.val%128 := by omega
  have hpos' : f.pos u i = b.afterKey (Rescale.start b.g) := by
    rw [hpos]
    simp [Stats.Cell.point,Stats.Cell.request,Stats.Request.pc,Block.next,Block.afterKey,
      Rescale.start,hz.ne,h.lane.group]
  have hl' : d.body[Rescale.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
    rw [hpos.symm.trans hpos'] at hl
    exact hl
  rcases Rescale.path H ht hz page hi hpos' hl' (hs page) ha hf hu with ⟨one,skip⟩ | ⟨seg,atPos⟩
  · left
    refine ⟨one,?_⟩
    obtain ⟨_,_,_,tw,a,hw',fp,vp⟩ := hw
    apply H.carry hz (Nat.mod_lt _ (by decide : 0 < 128)) hc h'.accumulator tw hw' fp vp
    refine .inl ⟨a,?_⟩
    intro v q r k m
    obtain rfl : v = u := Prod.ext (Fin.ext (m.cta.trans ht.cta.symm))
      (Fin.ext (by rw [m.owner,he]; rfl))
    exact skip k m.valid.2.2.2.1 m.point.reached
  · right
    rw [← Nat.div_add_mod col 16] at hw ⊢
    exact Rescale.applied H ht hrw hz h'.accumulator hl' (hs page) ha seg atPos
      (by omega : col/16 < 8) (by omega : col%16 < 16) hw

#print axioms Invariant.rescale

end Lachesis.FA4.Out
