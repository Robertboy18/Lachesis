import Proofs.FA4Clc.Matrix.Optional

/-!
# Ordering instructions on the actual path

A softmax lane has a different sequence of program counters in each
of the three bodies. The engine's second fence for a PV is in the
same visit as its first, even when the product falls in the tail.
Only the correction arm can omit the fences around a transfer.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread)
open FA4.Matrix (Marker)
open Paths (Row rowAt listed)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Flow.Barriers.Mailbox.Stream}
  {f : Profile ℓ runs} {w : Work ℓ} {p : Point} {m : Marker} {n pc : Nat}

private def sites : Marker → List Nat
  | .after => [873,934,986,1006,1072,1098,1118,1231,1251,1273,1293,
      1450,2858,4272,5415,5645,5877,6230]
  | .before => [2667,2680,4081,4094,5034,5047,5627,5857,6214,6568]
  | .wait false => [1503,2911,4325,5626,5856,6166,6519]
  | .wait true => [2666,2679,4080,4093,5033,5046,5625,5855]
  | .sync => [2681,4095,5048]

private def test (d : KDecoded) (m : Marker) :=
  (sites m).all fun pc => d.body[pc]?.any fun (g,i) =>
    g.isNone && port i == some { tag := m.call.tag }

private theorem marked :
    (decodeKernelText text).toOption.map (fun d =>
      [.after,.before,.wait false,.wait true,.sync].all (test d)) = some true := by
  native_decide

private theorem Mark.at_site (hm : Mark w f t p m) : p.pc ∈ sites m := by
  cases hm with
  | pv b last _ =>
    rcases b.halves with hg|hg <;> cases last <;>
      simp only [Block.afterP,Block.afterKey,hg] <;> split_ifs <;> decide
  | drain b _ _ | waitDrain b _ _ | doneDrain b _ =>
    rcases b.halves with hg|hg <;>
      simp only [Block.afterO,Block.waitDrain,Block.doneDrain,Block.tail,hg] <;> decide
  | rescale b _ _ _ endpt =>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at endpt
    rcases endpt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases b.halves with hg|hg <;>
      simp only [Block.afterRescale,Block.waitRescale,Block.doneRescale,Block.afterKey,hg] <;> decide
  | start _ _ | query _ _ | key _ _ _ => dsimp only; decide
  | _ =>
    simp only [Block.afterS,Block.waitScore,Block.waitPack,Block.done,Block.waitLate,
      Block.doneLate,Block.warpP,Block.atKey,Block.softPC]
    split_ifs <;> decide

theorem Mark.seen (hm : Mark w f t p m)
    (hd : decodeKernelText text = .ok d) (H : Paths.ProfileOf tape win v f)
    (hit : n < (runs t).length) (pos : f.pos t n = p) :
    Seen ((ℓ.prog d).env t) ((tape t).st n) (some (m.call.eval (fun _ => 0))) := by
  have yes : test d m := List.all_eq_true.mp (FA4.of_decode marked hd) m
    (by cases m with | wait b => cases b <;> decide | _ => decide)
  have line := List.all_eq_true.mp yes p.pc hm.at_site
  simp only [Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at line
  obtain ⟨⟨g,i⟩,found,empty,cmd⟩ := line
  obtain rfl : g = none := Option.isNone_iff_eq_none.mp empty
  rw [← pos,H.pc hit] at found
  refine ⟨i,[],⟨none,found,rfl⟩,[],[],cmd,?_,rfl⟩
  cases m <;> rfl

set_option maxHeartbeats 1500000 in
theorem Mark.prior (hm : Mark w f t p m)
    (hd : decodeKernelText text = .ok d) (H : Paths.ProfileOf tape win v f)
    (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home) :
    f.Prior d t p := by
  cases hm with
  | rescale b valid arm used pts => exact Optional.scale_prior hd H home atC b valid arm used pts
  | drain b valid used => exact (Optional.drain_prior hd H home atC b valid used).1
  | waitDrain b valid used => exact (Optional.drain_prior hd H home atC b valid used).2
  | start b warp | query b warp =>
    have hi := Nat.le_of_lt_succ b.ht
    apply H.earlier home atC
    refine ⟨.inl ⟨hi,Nat.zero_le _⟩,?_⟩
    simp [Row.pcs,rowAt,hi,Row.extra,warp]
  | key b more warp =>
    have hi := Nat.le_of_lt_succ b.ht
    have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
    apply H.earlier home atC
    refine ⟨.inl ⟨hi,hz.step⟩,?_⟩
    simp [Row.pcs,rowAt,hi,hz,more,Row.extra,warp]
  | pv b last warp =>
    have hi := Nat.le_of_lt_succ b.ht
    have hz := b.hz
    apply H.earlier home atC
    refine ⟨.inl ⟨hi,by change b.z+1 ≤ w.extra b.tile+1; omega⟩,?_⟩
    rcases b.halves with hg|hg <;> cases last <;>
      by_cases endKey : b.z+1 = 1+w.extra b.tile
    all_goals first
      | simp [Row.pcs,rowAt,hi,Row.extra,warp,hg,endKey]; done
      | simp [Row.pcs,rowAt,hi,Row.extra,warp,hg,endKey,show b.z+1 ≤ w.extra b.tile by omega]
  | doneDrain b group =>
    have hi := Nat.le_of_lt_succ b.ht
    apply H.earlier home atC
    refine ⟨.inl ⟨hi,by change 1+w.extra b.tile ≤ w.extra b.tile+1; omega⟩,?_⟩
    rcases b.halves with hg|hg <;>
      simp [Row.pcs,rowAt,hi,Row.extra,hg,show ¬t.2.val/32 < 8 by omega,
        show t.2.val/32 < 12 by omega]
  | score b soft | waitScore b soft | waitPack b soft | done b soft | waitLate b soft
    | doneLate b soft | warpP b soft =>
    have hi := Nat.le_of_lt_succ b.ht
    have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
    have low : t.2.val/32 < 8 := by have := b.hg; omega
    apply H.earlier home atC
    refine ⟨.inl ⟨hi,hz.step⟩,?_⟩
    by_cases head : b.z = 0 <;> by_cases masked : b.z ≤ w.masks b.tile <;>
      simp [Row.pcs,rowAt,hi,hz,Row.extra,low,head,masked,Paths.soft,Block.softPC]

end Lachesis.FA4Clc.Proof.Matrix
