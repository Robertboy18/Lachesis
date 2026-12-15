import Proofs.FA4.Protocol.Steps

/-! # Shared output buffers pass between correction and epilogue -/

namespace Lachesis.FA4.Protocol

open Site

variable {n k b m j t : Nat} {p : Point}

private theorem full_bound (hb : b = 208 ∨ b = 216)
    (ha : Realized n k (slot n k (.mb b) m j)) : m < n := by
  rcases hb with rfl|rfl <;> simp [slot] at ha <;> exact ha.lane (by intros; rfl)

private theorem empty_bound (hb : b = 208 ∨ b = 216)
    (ha : Realized n k (slot n k (.mb (b+16)) m j)) : m < n := by
  rcases hb with rfl|rfl <;> simp [slot] at ha <;> exact ha.lane (by intros; rfl)

private theorem corr_return (hb : b = 208 ∨ b = 216) (hm : m < n) (hj : j < 128) (k : Nat) :
    BeforeSlot n k (.mb (b+16)) m (slot n k (.mb b) m j) := by
  have hu : ¬256+j < 256 := by omega
  have hv : 256+j < 384 := by omega
  rcases hb with rfl | rfl <;> simp [slot] <;> rintro u win p ⟨rfl,rfl⟩
  · exact ⟨⟨m+1,k,4039⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩,
      by simp [siteAt,tile,stage,hm,hu,hv,correction],rfl⟩
  · exact ⟨⟨m+1,k,4399⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩,
      by simp [siteAt,tile,stage,hm,hu,hv,correction],rfl⟩

private theorem epi_return (hb : b = 208 ∨ b = 216) (hm : m < n) (hj : j < 32) (k : Nat) :
    BeforeSlot n k (.mb b) (m+1) (slot n k (.mb (b+16)) m j) := by
  have hu : ¬416+j < 256 := by omega
  have hv : ¬416+j < 384 := by omega
  have hw : ¬416+j < 416 := by omega
  have hx : 416+j < 448 := by omega
  rcases hb with rfl|rfl <;> simp [slot] <;> rintro u win p ⟨rfl,rfl⟩
  · exact ⟨⟨m+1,0,197⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩,
      by simp [siteAt,tile,hm,hu,hv,hw,hx,epilogue],rfl⟩
  · exact ⟨⟨m+1,0,210⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩,
      by simp [siteAt,tile,hm,hu,hv,hw,hx,epilogue],rfl⟩

theorem reuse_output (hb : b = 208 ∨ b = 216) (hj : j < (Word.mb b).mode.slots)
    (ha : Realized n k (slot n k (.mb b) (m+1) j)) : Reuse n k (.mb b) (m+1) j := by
  have hm := full_bound hb ha
  have hj' : j < 128 := by rcases hb with rfl|rfl <;> exact hj
  exact Chain.next (corr_return hb hm hj' k) (.here (epi_return hb (by omega) (by decide) k))

theorem reuse_free (hb : b = 208 ∨ b = 216) (hj : j < (Word.mb (b+16)).mode.slots)
    (ha : Realized n k (slot n k (.mb (b+16)) m j)) : Reuse n k (.mb (b+16)) m j := by
  have hm := empty_bound hb ha
  have hj' : j < 32 := by rcases hb with rfl|rfl <;> exact hj
  exact Chain.next (epi_return hb hm hj' k) (.here (corr_return hb hm (by decide) k))

theorem protect_epi (hb : b = 208 ∨ b = 216) (hk : 0 < k)
    (hg : Guards t p (slot n k (.mb (b+16)) m (t%32))) :
    Protected n k t p (.mb b) (m+1) := by
  apply Protected.first hk
  intro ha
  exact .via (corr_return hb (full_bound hb ha) (by decide) k) (Nat.lt_succ_self m)
    (seat := t%32) (by rcases hb with rfl|rfl <;> exact Nat.mod_lt t (by decide))
    (.here hg)

theorem protect_corr (hb : b = 208 ∨ b = 216) (hk : 0 < k)
    (hg : Guards t p (slot n k (.mb b) m (t%128))) :
    Protected n k t p (.mb (b+16)) m := by
  apply Protected.first hk
  intro ha
  exact .via (epi_return hb (empty_bound hb ha) (by decide) k) (Nat.lt_succ_self m)
    (seat := t%128) (by rcases hb with rfl|rfl <;> exact Nat.mod_lt t (by decide))
    (.here hg)

theorem protect_output_drain (hk : 0 < k) (p : Point) (n t : Nat) :
    Protected n k t p (.mb 232) n :=
  .first hk fun ha => ((empty_bound (.inr rfl : 216 = 208 ∨ 216 = 216) ha).false).elim

end Lachesis.FA4.Protocol
