import Proofs.FA4.Output.Ship.Layout
import Proofs.FA4.Output.Ship.RF
import Proofs.FA4.Output.Ship.Store
import Proofs.Kit.Value.Multiply

/-! # From a correction word to the global output

The tensor store reads the bytes of this pass. The shared word contains
two halves, and the copy can include many rows. Only the two positions
corresponding to the selected element are needed in the global write.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c e z a : Nat} {x : E} {b : Matrix.Block ℓ c} {ls : List Loc}

/-- Find the global writer of an in-bounds half, retaining the byte
positions required by the final observation. -/
theorem ship (H : History d f G) (hv : TileShape ℓ d) (ht : Matrix.Correction c t) (he : e < 128)
    (hw : Write f G t b.tile b.g (e/8) (e%8/2) x) (hz : G.wv x = .num z)
    (ha : (mapAt ℓ d 8).bind (elemAddr · [e,256*query ℓ (work ℓ c b.tile) + 128*b.g + t.2.val%128,
      head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]) = some a) (hls : bytesAt ℓ a 2 = some ls) :
    ∃ w n, ¬G.IsInit w ∧ G.Writes w ∧ G.wv w = .num n ∧
      ∀ (i : Nat) l, ls[i]? = some l → (∃ p : Nat, (G.fp w)[p]? = some l) ∧
        ∀ p : Nat, (G.fp w)[p]? = some l →
          (Val.num n).part 8 p = (Val.num (bits z (16*(e%2)) 16)).part 8 i := by
  obtain ⟨s,n,src,dst,v,j,r,w,m,ps,hc,-,-,hr,hc₀,drain,hm,hb,hs,hd,-⟩ :=
    H.store t hw.tile hw.half (by omega : e/64 < 2)
  rw [ht.cta] at hb
  rw [hm,Option.bind_some] at ha
  have len : ls.length = 2 := (mapM_getElem? hls).1.trans List.length_range
  have fp : G.fp w = dst := by rw [Exec.fp,hc₀]
  let half := bits z (16*(e%2)) 16
  have byte (q : Nat) (l : Loc) (hl : ls[q]? = some l) :
      ∃ p : Nat, (G.fp w)[p]? = some l ∧ (∀ p' : Nat, (G.fp w)[p']? = some l → p = p') ∧
        (G.wv w).part 8 p = some (bits half (8*q) 8) := by
    have hq : q < 2 := len ▸ (List.getElem?_eq_some_iff.mp hl).1
    have ha' : ℓ.allocLoc 1 (a+q) = some l := by
      have h := ((mapM_getElem? hls).2 q).trans hl
      rw [List.getElem?_range hq] at h
      exact h
    obtain ⟨p,hp,hp',hu⟩ := output_byte H.book.input.decode H.book.input.contract hv hw.half he hq
      hm hb hs hd ha ha'
    rw [hc] at hp
    let sh := shared t.1 (vectorBase t.2 b.g (e/8) + (e%8/2)*4 + (2*(e%2)+q))
    have hr' : (G.fp r)[p]? = some sh := by rw [Exec.fp,hr]; exact hp
    have hw' : (G.fp x)[2*(e%2)+q]? = some sh := by
      obtain ⟨_,_,hx⟩ := hw.ev
      simp only [Exec.fp,hx,Ev.fp,word,List.getElem?_map,
        List.getElem?_range (by omega : 2*(e%2)+q < 4),Option.map_some]
      rfl
    have delivery : G.Delivers x r p 8 (bits half (8*q) 8) := by
      refine ⟨sh,_,H.drain_rf hw drain (List.mem_of_getElem? hw') (List.mem_of_getElem? hr'),
        hw',hr',by rw [H.matrix.events.space]; rfl,?_⟩
      apply Val.subpart (y := half) hq
      rw [hz,Nat.mod_eq_of_lt (show half < 2^(2*8) from Nat.mod_lt _ (Nat.two_pow_pos _))]
      rfl
    rw [fp]
    exact ⟨p,hp',hu,delivery.copy H.matrix.admitted H.valid hr hc₀⟩
  have hnum : ∃ n, G.wv w = .num n := by
    obtain ⟨_,_,_,h⟩ := byte 0 _ (List.getElem?_eq_getElem (by omega : 0 < ls.length))
    cases h' : G.wv w <;> rw [h'] at h <;> first | contradiction | exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := hnum
  refine ⟨w,y,by simp [Exec.IsInit,hc₀],by simp [Exec.Writes,Exec.acc?,hc₀,Lachesis.Op.writes],
    hy,fun i l hl => ?_⟩
  obtain ⟨p,hp,hu,hv⟩ := byte i l hl
  refine ⟨⟨p,hp⟩,?_⟩
  intro p' hp'
  rw [← hu _ hp',← hy]
  exact hv

#print axioms ship

end Lachesis.FA4.Out.History
