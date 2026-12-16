import Proofs.FA4.Output.Correction.Path
import Proofs.FA4.Output.Incoming
import Proofs.Kit.Value.Registers.Lane

/-! # The two possible writers of the next PV input -/

namespace Lachesis.FA4.Timeline

open Front Flow Lachesis.FA4.Matrix Out
open Lachesis.Float (f32)
open Rescale (Layout)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : Timeline ℓ B E} {c j k row col dst w z i a n : Nat} {b b' : B}
  {u : Thread ℓ} {y : ThreadTape d runs u} {addr : Src Reg}
  {O : Nat → Nat} {s : Layout}

private theorem product (hs : (y.st (i+1)).regs dst = some a) (ha : a < 2^32)
    (load : ∀ {v}, Origin.Gives y i (.tensor (s.offset .rescaleLd j) k) v → v = w ∧ v < 2^32)
    (hg : Origin.Gives y i (s.scaled j k (.source 1 (.reg dst))) n) :
    (Softmax.single .mul).gives [w,a] n := by
  unfold Layout.scaled Softmax.pair Softmax.packed at hg
  obtain ⟨v,z,hv,hz,hmul⟩ := hg.binary_lane (show k%2 < 2 by omega)
  rw [ite_self] at hz
  obtain rfl : z = a := Option.some.inj ((Origin.gives_source.mp hz).symm.trans hs)
  have htensor : Origin.Gives y i (.tensor (s.offset .rescaleLd j) k) v := by
    split at hv
    · rwa [show 2*(k/2) = k by omega] at hv
    · rwa [show 2*(k/2)+1 = k by omega] at hv
  obtain ⟨rfl,hw⟩ := load htensor
  rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt ha] at hmul
  exact hmul

theorem Incoming.corrected (next : D.Incoming c f G b' (z+1) row O) (F : D.Facts c d f G)
    (valid : ¬G.Invalid) (hn : D.phase b' = D.phase b+1) (hgroup : D.group b' = D.group b)
    (hr : row < 128) (hc : col < 128) (hw : D.word G c b true 7 row col w)
    (check : Rescale.check d s)
    (hl : d.body[s.start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (y.st (i+1)).regs dst = some a) (ha : a < 2^32)
    (choice : (a = 0x3f800000 ∧ ∀ j < 8, ¬f.reached u (D.lane b .rescaleSt j)) ∨
      Origin.Segment y i (s.code d) ∧
        ∀ op, op = .rescaleLd ∨ op = .rescaleSt → ∀ j < 8,
          i+s.offset op j < (runs u).length ∧ f.pos u (i+s.offset op j) = D.lane b op j)
    (owner : ∀ {t q e j}, D.move t q e b j .rescaleSt row (baseCol true (D.group b)+col) →
      j < 8 ∧ f.reached u (D.lane b .rescaleSt j))
    (load : ∀ {j k v}, j < 8 → k < 16 → col = 16*j+k →
      f.pos u (i+s.offset .rescaleLd j) = D.lane b .rescaleLd j →
      Origin.Gives y i (.tensor (s.offset .rescaleLd j) k) v → v = w ∧ v < 2^32)
    (write : ∀ {j k m r}, j < 8 → k < 16 → col = 16*j+k →
      (runs u)[m]? = some r → f.pos u m = D.lane b .rescaleSt j →
      let l := Loc.cell c row (baseCol true (D.group b)+col)
      ∃ q e v, r.unit[0]?.bind (·[k]?) = some ⟨[l],.write .weak v⟩ ∧
        G.ev e = .unit q ⟨[l],.write .weak v⟩ ∧ D.touch u (D.lane b .rescaleSt j) q e ∧
        D.move u q e b j .rescaleSt row (baseCol true (D.group b)+col)) :
    (a = 0x3f800000 ∧ O col = w) ∨ (Softmax.single .mul).gives [w,a] (O col) := by
  rcases choice with ⟨one,skip⟩|⟨seg,atPos⟩
  · obtain ⟨_,_,_,tw,acc,writes,fp,vp⟩ := hw
    refine .inl ⟨one,next.carry F valid hn hgroup hr hc tw writes fp vp (.inl ⟨acc,?_⟩)⟩
    intro t q e j mv
    exact skip j (owner mv).1 (owner mv).2
  right
  have hj : col/16 < 8 := by omega
  have hk : col%16 < 16 := by omega
  have pos := atPos .rescaleSt (.inr rfl) _ hj
  have recorded := List.getElem?_eq_getElem pos.1
  obtain ⟨q,e,v,ub,ev,te,mv⟩ := write hj hk (Nat.div_add_mod col 16).symm recorded pos.2
  obtain ⟨n,hg,eq⟩ := seg.tc_store (Rescale.store check hl hj hk) recorded ub
  have mul := product hs ha (fun h => load hj hk (Nat.div_add_mod col 16).symm
    (atPos .rescaleLd (.inl rfl) _ hj).2 h) hg
  have hlt := AluOp.gives_f32_lt mul
  rw [Nat.mod_eq_of_lt hlt] at eq
  subst v
  have he : G.Writes e := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
  have fp : (G.fp e)[0]? = some (.cell c row (baseCol true (D.group b)+col)) := by
    rw [Exec.fp,ev]; rfl
  have vp : (G.wv e).part 32 0 = some n := by
    simp [Exec.wv,Exec.acc?,ev,Val.part,bits,Nat.mod_eq_of_lt hlt,-Nat.reducePow]
  rw [next.carry F valid hn hgroup hr hc te he fp vp (.inr ⟨_,mv⟩)]
  exact mul

#print axioms Incoming.corrected
end Lachesis.FA4.Timeline
