import Proofs.FA4.Host
import Proofs.FA4.Addresses
import Proofs.FA4.Output.InputLayout
import Proofs.Kit.Value.Dot

/-!
# From the launch shape to tensor indices

The tile claim permits clipped copies and an incomplete last batch. For the tensor
claim the logical rows have to be present, the grid-stride loop must cover every
batch, and the signed LSE guard must agree with the unsigned row index.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)

/-- The two layouts use the same tensor-map coordinates. The way the
CTA obtains them is irrelevant for address validity. -/
structure Mapped (ℓ : KLaunch) (d : KDecoded) (nh nb : Nat) : Prop extends Swizzled ℓ d where
  /-- All four maps share the 128 columns, heads and batches. Extra
  physical rows are permitted. A shorter input would silently read zero
  and a shorter output would silently drop stores. -/
  dimensions : ∀ i ∈ [5,6,7,8], ∀ m ∈ mapAt ℓ d i, ∃ rows,
    mapRows (seqQ ℓ) (seqK ℓ) i ≤ rows ∧ m.axes.map (·.size) = [128,rows,nh,nb]

/-- Structural conditions for a statement about all logical elements. `TileShape`
supplies the key-count range, both it and `Mapped` the swizzle used by the shared-memory descriptors. -/
structure Shape (ℓ : KLaunch) (d : KDecoded) : Prop extends TileShape ℓ d, Mapped ℓ d (heads ℓ) (batches ℓ) where
  /-- K:5444–5461 uses a signed remaining count. A negative count can skip a
  valid LSE row, as witnessed by `Sample.guard_witness`. -/
  signed : seqQ ℓ < 2^31
  /-- K:209–221 splits the tile number by this divisor. Too few query blocks
  leave rows untouched and too many displace later heads. -/
  queryBlocks : blocks ℓ = (seqQ ℓ + 255) / 256
  /-- A partial last batch would leave some of its heads or rows unwritten. -/
  wholeBatches : blocks ℓ * heads ℓ ∣ tiles ℓ

variable {ℓ : KLaunch} {d : KDecoded}

theorem Mapped.of_host {x : Host} {nh nb : Nat}
    (maps : ∀ i ∈ [5,6,7,8], mapAt ℓ d i = some (x.view i))
    (hq : seqQ ℓ = x.sq) (hk : seqK ℓ ≤ x.sk) (hh : nh = x.nh) (hb : nb = x.nb) :
    Mapped ℓ d nh nb := by
  refine ⟨⟨fun i hi => ?_⟩,fun i hi => ?_⟩
  · rw [maps i hi]
    simp only [Option.mem_def,Option.some.injEq,forall_eq']
    exact ⟨rfl,rfl⟩
  · rw [maps i hi,hh,hb,hq]
    simp only [Option.mem_def,Option.some.injEq,forall_eq']
    exact ⟨mapRows x.sq x.sk i,by unfold mapRows; split <;> first | exact hk | exact le_rfl,rfl⟩

theorem _root_.Lachesis.FA4.Host.Range.shape {x : Host} (hx : x.Range)
    (hd : decodeKernelText text = .ok d) : Shape (launch x) d := by
  have hk : seqK (launch x) = x.sk := hx.seqK_eq
  have maps := Mapped.of_host (x:=x) (fun _ => Host.mapAt_launch hd x) hx.seqQ_eq hk.le
    hx.heads_eq.1 hx.batches_eq
  refine { keys := by rw [hk]; exact hx.keys
           signed := by rw [hx.seqQ_eq]; exact hx.rows.2
           swizzle := maps.swizzle
           dimensions := maps.dimensions
           queryBlocks := ?_
           wholeBatches := ?_ }
  · rw [hx.blocks_eq.1,hx.seqQ_eq]
    rfl
  · rw [hx.blocks_eq.1,hx.heads_eq.1,hx.tiles_eq]
    exact ⟨x.nb,rfl⟩

namespace Mapped

variable {q nh nb : Nat}

/-- Both bytes of a mapped element belong to the footprint of a
128 by 64 tensor copy, including in the physical padding of a prefix. -/
theorem reaches (hs : Mapped ℓ d nh nb) (hc : Forward ℓ d q nh nb) {i e r h b a : Nat} {m : Tmap}
    (hi : i ∈ [5,6,7,8]) (hm : m ∈ mapAt ℓ d i) (ht : Tile m)
    (helem : elemAddr m [e,r,h,b] = some a) : ∀ j < 2, Reaches m (a+j) := by
  obtain ⟨ho,hbase⟩ := map_admitted hc.admits (i := i) hm
  have hal : m.base % 16 = 0 := by
    by_contra hne
    simp [KLaunch.allocLoc,hne] at hbase
  obtain ⟨ps,hp⟩ := Option.isSome_iff_exists.mp
    (ht.bytes_some ho hal (↑(e/64)) (↑r) (↑h) (↑b) 0)
  have hp' : m.bytes [↑(64*(e/64)),↑r,↑h,↑b] 0 = some ps := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hp
  intro j hj
  have hpair := tile_byte ht (hs.swizzle i hi m hm) hp' (by decide : 0 < 128)
    (Nat.mod_lt e (by decide : 0 < 64)) hj
  simp only [Nat.div_add_mod,Nat.add_zero,helem,Option.map_some] at hpair
  exact ⟨_,_,_,_,hp,hpair,rfl⟩

/-- No valid Q, K, V or O index uses the out-of-bounds branch of `elemAddr`. -/
theorem address (hs : Mapped ℓ d nh nb) (hc : Forward ℓ d q nh nb) {i e r h b : Nat}
    (hi : i ∈ [5,6,7,8]) (he : e < 128)
    (hr : r < mapRows (seqQ ℓ) (seqK ℓ) i)
    (hh : h < nh) (hb : b < nb) :
    ∃ m a, m ∈ mapAt ℓ d i ∧ elemAddr m [e,r,h,b] = some a ∧
      ∀ j < 2, Reaches m (a+j) := by
  obtain ⟨m,hm,ht⟩ := hc.maps i hi
  obtain ⟨rows,hrows,hsize⟩ := hs.dimensions i hi m hm
  obtain ⟨u,v,w,x,ha,_⟩ := ht.axes
  simp only [ha,List.map_cons,List.map_nil,List.cons.injEq] at hsize
  have good : (elemAddr m [e,r,h,b]).isSome := by
    simp [elemAddr,ha,hsize.1,hsize.2.1,hsize.2.2.1,hsize.2.2.2.1,he,hr.trans_le hrows,hh,hb]
  obtain ⟨a,helem⟩ := Option.isSome_iff_exists.mp good
  exact ⟨m,a,hm,helem,hs.reaches hc hi hm ht helem⟩

theorem output (hs : Mapped ℓ d nh nb) (hc : Forward ℓ d q nh nb) {e r h b : Nat}
    (he : e < 128) (hr : r < seqQ ℓ) (hh : h < nh) (hb : b < nb) :
    ∃ a ls, (mapAt ℓ d 8).bind (elemAddr · [e,r,h,b]) = some a ∧ bytesAt ℓ a 2 = some ls := by
  obtain ⟨m,a,hm,ha,reach⟩ := hs.address hc (i := 8) (by decide) he hr hh hb
  have existsBytes : (bytesAt ℓ a 2).isSome :=
    mapM_isSome (fun j hj => (hc.output m hm).1 _ (reach j (List.mem_range.mp hj)))
  obtain ⟨ls,hl⟩ := Option.isSome_iff_exists.mp existsBytes
  exact ⟨a,ls,by rw [Option.mem_def.mp hm,Option.bind_some,ha],hl⟩

end Mapped

/-- The two initialized bytes at a reached tensor element determine
its reference word, including in a physically padded input. -/
theorem input_at {q nh nb i a : Nat} {m : Tmap} {xs : List Nat}
    (hc : Forward ℓ d q nh nb) (hi : i ∈ [5,6,7]) (hm : m ∈ mapAt ℓ d i)
    (ha : elemAddr m xs = some a) (reach : ∀ j < 2, Reaches m (a+j)) :
    Holds ℓ d a ∧ Holds ℓ d (a+1) ∧ word16 ℓ d i xs = initByte ℓ d a + 256 * initByte ℓ d (a+1) := by
  have hold := hc.inputs i hi m hm
  exact ⟨hold _ (reach 0 (by decide)),hold _ (reach 1 (by decide)),
    by simp [word16,Option.mem_def.mp hm,ha]⟩

theorem Shape.address (hs : Shape ℓ d) (hc : Contract ℓ d) {i e r h b : Nat}
    (hi : i ∈ [5,6,7,8]) (he : e < 128)
    (hr : r < mapRows (seqQ ℓ) (seqK ℓ) i)
    (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ m a, m ∈ mapAt ℓ d i ∧ elemAddr m [e,r,h,b] = some a ∧
      ∀ j < 2, Reaches m (a+j) :=
  Mapped.address hs.toMapped hc.toForward hi he hr hh hb

/-- The reference reads both initialized bytes of each logical input. -/
theorem Shape.input (hs : Shape ℓ d) (hc : Contract ℓ d) {i e r h b : Nat}
    (hi : i ∈ [5,6,7]) (he : e < 128) (hr : r < mapRows (seqQ ℓ) (seqK ℓ) i)
    (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ a, (mapAt ℓ d i).bind (elemAddr · [e,r,h,b]) = some a ∧
      Holds ℓ d a ∧ Holds ℓ d (a+1) ∧
      word16 ℓ d i [e,r,h,b] = initByte ℓ d a + 256 * initByte ℓ d (a+1) := by
  obtain ⟨m,a,hm,ha,reach⟩ := hs.address hc (List.mem_append_left [8] hi) he hr hh hb
  exact ⟨a,by rw [Option.mem_def.mp hm,Option.bind_some,ha],input_at hc.toForward hi hm ha reach⟩

theorem Shape.output (hs : Shape ℓ d) (hc : Contract ℓ d) {e r h b : Nat}
    (he : e < 128) (hr : r < seqQ ℓ) (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ a ls, (mapAt ℓ d 8).bind (elemAddr · [e,r,h,b]) = some a ∧ bytesAt ℓ a 2 = some ls :=
  Mapped.output hs.toMapped hc.toForward he hr hh hb

/-- An arbitrary tensor-map lookup is either a logical entry or clipped. -/
theorem host_word {x : Host} {i : Nat}
    (map : mapAt ℓ d i = some (x.view i)) {P : Nat → Prop} (hz : P 0)
    (hp : ∀ r < mapRows x.sq x.sk i, ∀ e < 128, ∀ h < x.nh, ∀ b < x.nb,
      P (word16 ℓ d i [e,r,h,b])) (xs : List Nat) : P (word16 ℓ d i xs) := by
  cases h : elemAddr (x.view i) xs with
  | none => simpa [word16,map,h] using hz
  | some a =>
    unfold elemAddr at h
    split at h
    next good =>
      obtain ⟨e,r,k,b,rfl⟩ := List.length_eq_four.mp (show xs.length = 4 from good.1)
      simp [Host.view,tensor] at good
      exact hp _ good.2.1 _ good.1 _ good.2.2.1 _ good.2.2.2
    next => cases h

/-- For the host, checking the scale and just the logical entries of the three
tensors is equivalent to the data premise used in the tile proof. -/
theorem _root_.Lachesis.FA4.Host.values_iff (x : Host) (hd : decodeKernelText text = .ok d) :
    Values f16 (launch x) d ↔
      (f32.ex false x.scaleBits).pos = true ∧
      (∀ i ∈ [5,6,7], ∀ r < mapRows x.sq x.sk i, ∀ e < 128, ∀ h < x.nh, ∀ b < x.nb,
        (f16.ex false (word16 (launch x) d i [e,r,h,b])).fin = true) ∧
      (∀ r < x.sk, ∀ e < 128, ∀ h < x.nh, ∀ b < x.nb, |input f16 (launch x) d 7 r e h b| ≤ 2^15) := by
  rw [← x.scale_eq]
  constructor
  · intro hv
    exact ⟨hv.scale,fun i hi _ _ _ _ _ _ _ _ => hv.finite i hi _,
      fun _ _ _ _ _ _ _ _ => hv.magnitude _⟩
  · rintro ⟨hc,hf,hm⟩
    have finite (i) (hi : i ∈ [5,6,7]) (xs) : (f16.ex false (word16 (launch x) d i xs)).fin = true :=
      host_word (x := x) (P := fun w => (f16.ex false w).fin = true)
        (Host.mapAt_launch hd x (List.mem_append_left [8] hi)) rfl (hf i hi) xs
    refine ⟨hc,finite,fun i hi xs => (Numerics.Operand.half (finite i (by simp at hi ⊢; omega) xs)).bound,
      host_word (x := x) (i := 7) (P := fun w => |val f16 w| ≤ 2^15)
        (Host.mapAt_launch hd x (by decide)) ?_ hm⟩
    norm_num [val, show f16.ex false 0 = .num false 0 1 (-24) from rfl, Float.Ex.toRat]

#print axioms Host.values_iff
#print axioms Host.Range.shape
#print axioms Shape.input
#print axioms Shape.output

end Lachesis.FA4.Out
