import Proofs.FA4.Matrix.Shared

/-! # The matrix engine and lane transfers stay off the barrier words -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {t : Thread ℓ} {w : Bool} {p : Point} {r : StepOut Loc} {l : Loc}
  {c b x : Nat} {tr : Bool}

private theorem tile_off (h : inTile x tr b) (hb : 240 ≤ b) (hl : l ∈ tileBytes c x tr) :
    OffWord l := by
  obtain ⟨_,hn,_,rfl⟩ := inTile.mem h hl
  exact hb.trans hn

private theorem dest_off {a : Mma} (hl : l ∈ dest c a) : OffWord l := by
  obtain ⟨_,_,rfl⟩ := dest_mem hl
  trivial

private theorem read_off {fp : List Loc} {o : AsyncOperand} (hm : multiplyAt ℓ t w p)
    (hr : (fp,o) ∈ reads t.1 (product (keys ℓ) p)) (hl : l ∈ fp) : OffWord l := by
  obtain ⟨u,z,a,_,_,hg,hj,hp⟩ := hm.site
  rw [hp,product_at hg hj] at hr
  rcases reads_mem hr with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,rfl,_⟩
  · unfold left Part.op at hl
    split_ifs at hl <;> first
      | contradiction
      | exact tile_off (q_in_tile hg hj) (by unfold qBase; omega) hl
      | (obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl; trivial)
  · unfold Part.op at hl
    split at hl
    · exact tile_off (v_in_tile (a.slot_lt (keys ℓ) u z) hj) (by unfold kvBase; omega) hl
    · exact tile_off (k_in_tile (a.slot_lt (keys ℓ) u z) hj) (by unfold kvBase; omega) hl
  · exact dest_off hl

theorem Records.other (h : Records ℓ t w p r) : FA4.Records t.1 none r := by
  rcases h with ⟨hm,hr⟩ | ⟨_,⟨d,s,mt,ho⟩,u,hu,hn,hj⟩
  · constructor
    · simp [hr.1,OtherEv]
    intro xs hxs a ha
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hxs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    rcases (hr.at_unit hq hj).2 with ⟨fp,o,v,he,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨fun _ hl => read_off hm (List.mem_of_getElem? he) hl,trivial⟩
    · exact ⟨fun _ hl => dest_off hl,trivial⟩
  · constructor
    · have ht (n : Nat) : (ℓ.env d t.1 t.2).meet n = .meet t.1 (t.2.val/32) n := rfl
      simp [ho,syncEvs,OtherEv,OtherAccess,OffWord,meetEv,ht]
    intro xs hxs a ha
    rw [hu] at hxs
    obtain rfl := List.mem_singleton.mp hxs
    obtain ⟨j,he⟩ := List.mem_iff_getElem?.mp ha
    have hb := (List.getElem?_eq_some_iff.mp he).1
    rw [hn] at hb
    specialize hj j hb
    split at hj <;> obtain ⟨_,h⟩ := hj <;> obtain rfl := Option.some.inj (he.symm.trans h) <;>
      simp [OtherAccess,OffWord]

end Lachesis.FA4.Matrix
