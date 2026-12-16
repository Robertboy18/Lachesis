import Proofs.FA4.Output.Ship.Layout
import Proofs.FA4.Output.Ends
import Proofs.FA4.Output.Ship.RF
import Proofs.FA4.Output.Ship.Store
import Proofs.Kit.Value.Multiply

/-! # From a correction word to the global output

The tensor store reads the bytes of this pass. The shared word contains
two halves, and the copy can include many rows. Only the two positions
corresponding to the selected element are needed in the global write.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c e z a : Nat} {x : E} {b : Matrix.Block ℓ c} {ls : List Loc}

/-- The tensor map and the issued record determine the ordered pair
of footprints. A reads-from edge for each of the two shared bytes
therefore suffices for the final 16-bit global observation. -/
theorem ship_bytes {s : Thread ℓ} {g i h b : Nat} {m : Tmap} {ps : List (Option Nat × Nat)}
    {src dst : List Loc} {v : Val} {r w j : E}
    (events : (ℓ.prog d).Executes runs G) (ends : Endpoints G) (valid : ¬G.Invalid)
    (tile : Tile m) (swizzle : m.span = 128 ∧ m.atom = 16)
    (loc : ∀ n < 232448, (ℓ.env d s.1 s.2).locate (.sp .shared) 1 (1024+n) = some (shared s.1 n))
    (hc : s.1 = t.1) (hg : g < 2) (he : e < 128)
    (hb : m.bytes (outputCoords i h b g (e/64)) (1024 + (oBase g + 16384*(e/64))) = some ps)
    (hs : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
        ((ℓ.env d s.1 s.2).locate (.sp .shared) 1) = some src)
    (hd : (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some dst)
    (ha : elemAddr m [e,256*i + 128*g + t.2.val%128,h,b] = some a)
    (hls : bytesAt ℓ a 2 = some ls)
    (hr : G.ev r = .unit j ⟨src,.read .weak (.feed .src) v⟩)
    (hc₀ : G.ev w = .unit j ⟨dst,.copy r⟩)
    (hw : ∃ n y, G.ev x = .own t (t,n) 0
      (.acc ⟨word t.1 (vectorBase t.2 g (e/8)) (e%8/2),.write .weak y⟩))
    (hz : G.wv x = .num z) (rf : ∀ l, G.In x l → G.In r l → G.rf x l r) :
    let half := bits z (16*(e%2)) 16
    half < 2^16 ∧ ∀ v, Ends G ls v ↔ v = half := by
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
    obtain ⟨p,hp,hp',hu⟩ := output_byte tile swizzle loc hg he hq
      hb hs hd ha ha'
    rw [hc] at hp
    let sh := shared t.1 (vectorBase t.2 g (e/8) + (e%8/2)*4 + (2*(e%2)+q))
    have hr' : (G.fp r)[p]? = some sh := by rw [Exec.fp,hr]; exact hp
    have hw' : (G.fp x)[2*(e%2)+q]? = some sh := by
      obtain ⟨_,_,hx⟩ := hw
      simp only [Exec.fp,hx,Ev.fp,word,List.getElem?_map,
        List.getElem?_range (by omega : 2*(e%2)+q < 4),Option.map_some]
      rfl
    have delivery : G.Delivers x r p 8 (bits half (8*q) 8) := by
      refine ⟨sh,_,rf sh (List.mem_of_getElem? hw') (List.mem_of_getElem? hr'),
        hw',hr',by rw [events.space]; rfl,?_⟩
      apply Val.subpart (y := half) hq
      rw [hz,Nat.mod_eq_of_lt (show half < 2^(2*8) from Nat.mod_lt _ (Nat.two_pow_pos _))]
      rfl
    rw [fp]
    exact ⟨p,hp',hu,delivery.copy ends.admitted valid hr hc₀⟩
  have hnum : ∃ n, G.wv w = .num n := by
    obtain ⟨_,_,_,h⟩ := byte 0 _ (List.getElem?_eq_getElem (by omega : 0 < ls.length))
    cases h' : G.wv w <;> rw [h'] at h <;> first | contradiction | exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := hnum
  have small : half < 2^16 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have parts : ∀ (i : Nat) l, ls[i]? = some l → (∃ p : Nat, (G.fp w)[p]? = some l) ∧
      ∀ p : Nat, (G.fp w)[p]? = some l →
        (Val.num y).part 8 p = (Val.num half).part 8 i := by
    intro i l hl
    obtain ⟨p,hp,hu,hv⟩ := byte i l hl
    refine ⟨⟨p,hp⟩,?_⟩
    intro p' hp'
    rw [← hu _ hp',← hy]
    exact hv
  obtain ⟨hend,unique⟩ := ends.half hls (by simp [Exec.IsInit,hc₀])
    (by simp [Exec.Writes,Exec.acc?,hc₀,Lachesis.Op.writes]) hy small parts
  exact ⟨small,fun v => ⟨unique v,fun eq => eq.symm ▸ hend⟩⟩

/-- Both bytes of an in-bounds half from the scheduled FA4 pass. -/
theorem History.ship (H : History d f G) (hv : TileShape ℓ d) (ht : Matrix.Correction c t) (he : e < 128)
    (hw : Write f G t b.tile b.g (e/8) (e%8/2) x) (hz : G.wv x = .num z)
    (ha : (mapAt ℓ d 8).bind (elemAddr · [e,256*query ℓ (work ℓ c b.tile) + 128*b.g + t.2.val%128,
      head ℓ (work ℓ c b.tile),batch ℓ (work ℓ c b.tile)]) = some a) (hls : bytesAt ℓ a 2 = some ls) :
    let half := bits z (16*(e%2)) 16
    half < 2^16 ∧ ∀ v, Ends G ls v ↔ v = half := by
  obtain ⟨s,n,src,dst,v,j,r,w,m,ps,hc,-,-,hr,hc₀,drain,hm,hb,hs,hd,-⟩ :=
    H.store t hw.tile hw.half (by omega : e/64 < 2)
  rw [ht.cta] at hb
  rw [hm,Option.bind_some] at ha
  exact ship_bytes H.matrix.events H.endpoints H.valid
    (H.book.input.contract.tile_at (by simp : 8 ∈ [5,6,7,8]) hm)
    (hv.swizzle 8 (by simp) m hm)
    (fun _ lt => locate_shared H.book.input.decode H.book.input.contract (.inl rfl) _ _ lt
      (by decide) (Nat.mod_one _)) hc hw.half he hb hs hd ha hls hr hc₀ hw.ev hz
    (fun _ => H.drain_rf hw drain)

#print axioms History.ship

end Lachesis.FA4.Out
