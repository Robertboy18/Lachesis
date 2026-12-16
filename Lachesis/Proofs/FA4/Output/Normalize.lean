import Proofs.FA4.Output.Normalize.Lane
import Proofs.FA4.Output.Correction.Path

/-! # The final O word written to the staging buffer

The correction lane reaches the proxy fence after the statistics
exchange. The intervening segment contains each output transfer once.
Its store exists independently of any magnitude bound on the row.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Flow (Origin)
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {c : Nat} {b : Block ℓ c}
  {i j k dst sum e : Nat} {addr : Src Reg} {inspect : Cut.Inspection} {rows : List Cut.Row}

namespace Normalize

theorem path (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (hp : Cut.Page inspect f x rows) (hi : i < (runs u).length)
    (hpos : f.pos u i = b.afterKey (start b.g)) :
    Origin.Segment x i (code d b.g) ∧
    ∀ k < width b.g, i+k < (runs u).length ∧
      f.pos u (i+k) = b.afterKey (start b.g+k) := by
  have tile : b.tile < passes ℓ u.1 := by rw [ht.cta]; exact b.ht
  have ho := Staging.occurs (a := .proxy false b.g) (z := keys ℓ) (w := f.wins u)
    tile ⟨ht.group,rfl,b.hg⟩
  obtain ⟨j,hj,hend⟩ := H.reached (H.staging.required ⟨_,ho⟩)
  have he : f.pos u j = b.afterKey (start b.g+width b.g) := by
    rw [hend]
    simp [Block.afterKey,Staging.Op.point,width,Staging.Op.pc,start,Stats.Request.pc,hz]
  obtain ⟨live,path,atPos⟩ := Softmax.indexed (x:=x) (f:=f)
    (fun hk => Softmax.location hp hk) (straight H.book.input.decode b.hg)
    (by simp [width,Staging.Op.pc,start,Stats.Request.pc]) hi hj hpos he
  exact ⟨path,fun k hk => ⟨by omega,atPos _ hk.le⟩⟩

theorem vector (H : History d f G) (ht : Matrix.Correction c u)
    (hj : j < 16) (hk : k < 4) {r : StepOut Loc} (hr : (runs u)[i]? = some r)
    (hp : f.pos u i = (Staging.Op.vector b.g j).point b.tile (keys ℓ)) :
    ∃ ev z ls, Staging.Write f G u b.tile b.g j k ev ∧ G.wv ev = .num z ∧
      r.own[0]?.bind (·[k]?) = some (.acc ⟨ls,.write .weak z⟩) := by
  have tile : b.tile < passes ℓ u.1 := by rw [ht.cta]; exact b.ht
  have ho := Staging.occurs (a := .vector b.g j) (z := keys ℓ) (w := f.wins u)
    tile ⟨ht.group,rfl,b.hg,hj⟩
  obtain ⟨a,ha,rec₀⟩ := H.staging.record hr ⟨_,hp.symm ▸ ho⟩
  rw [hp] at ha rec₀
  obtain rfl := ho.unique ha
  obtain ⟨ev,z,hev,hv,he⟩ := component H.matrix.events hr rec₀ hk
  exact ⟨ev,z,_,⟨tile,ht.group,b.hg,hj,hk,⟨_,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hev⟩,
    _,_,hev⟩,hv,he⟩

/-- From a checked vector component to the tensor input and the
reciprocal used by its scalar product. Both proofs use this same store. -/
theorem staged (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (seg : Origin.Segment x i (code d b.g))
    (atPos : ∀ k < width b.g, i+k < (runs u).length ∧ f.pos u (i+k) = b.afterKey (start b.g+k))
    (he : e < 128) {cut : Nat → Bool} {p : Origin} {inv : Origin → Origin}
    (link : Origin.stored (code d b.g) (Origin.tables cut (code d b.g))
      (write b.g (e/2/4)) (e/2%4) 4 (source b.g (e/2) p inv)) :
    ∃ ev z, Staging.Write f G u b.tile b.g (e/8) (e%8/2) ev ∧ G.wv ev = .num z ∧ z < 2^32 ∧
      ∀ w, AccWord f G b true 7 (u.2.val%128) e w → ∃ r hi lo,
        Origin.Gives x i (inv p) r ∧
        (Softmax.single .mul).gives [w,r%2^32] (if e%2 = 0 then lo else hi) ∧
        Softmax.convert.gives [hi,lo] z := by
  have pSt := atPos (write b.g (e/8)) (by
    simp [write,width,Staging.Op.pc,start,Stats.Request.pc]
    split_ifs <;> omega)
  have pos : f.pos u (i+write b.g (e/8)) =
      (Staging.Op.vector b.g (e/8)).point b.tile (keys ℓ) := by
    rw [pSt.2]
    simp [write,Block.afterKey,hz,start,Staging.Op.point,Staging.Op.pc,Stats.Request.pc]
    split_ifs <;> omega
  have hr := List.getElem?_eq_getElem pSt.1
  obtain ⟨ev,z,ls,hw,hev,arr⟩ :=
    vector H ht (by omega : e/8 < 16) (by omega : e%8/2 < 4) hr pos
  rw [show e/2/4 = e/8 by omega,show e/2%4 = e%8/2 by omega] at link
  obtain ⟨v,hv,hz'⟩ := seg.store link hr arr
  obtain ⟨y,hy,hy',eq⟩ := pair_word hv
  have hzy : z = y := hz'.trans eq
  rw [hzy] at hev
  refine ⟨ev,y,hw,hev,hy',?_⟩
  intro w hw
  have pLd := atPos (load b.g (e/16)) (by
    simp [load,Lane.pc,start,width,Staging.Op.pc,Stats.Request.pc]
    omega)
  have pl : f.pos u (i+load b.g (e/16)) = b.lane .drain (e/16) := by
    rw [pLd.2]
    simp [Block.afterKey,Block.lane,Lane.site,Lane.pc,load,start,Stats.Request.pc]
    omega
  have hw' : AccWord f G b true 7 (u.2.val%128) (16*(e/16)+e%16) w := by
    rwa [Nat.div_add_mod]
  exact scalar_at (e:=e)
    (fun _ hv => H.output_load ht rfl (.inr ⟨rfl,hz⟩) (by omega) (by omega) hw' pl hv) hy

end Normalize

open Normalize

theorem History.normalize (H : History d f G) (ht : Matrix.Correction c u)
    (hz : b.z+1 = keys ℓ) (hp : Cut.Page inspect f x rows)
    (hi : i < (runs u).length) (hpos : f.pos u i = b.afterKey (start b.g))
    (hl : d.body[start b.g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (x.st (i+1)).regs dst = some sum) (he : e < 128) :
    ∃ ev z, Staging.Write f G u b.tile b.g (e/8) (e%8/2) ev ∧ G.wv ev = .num z ∧ z < 2^32 ∧
      ∀ w, AccWord f G b true 7 (u.2.val%128) e w → (f32.ex false sum).fin = true →
        0 < val f32 sum → ∃ r hi lo, Float.Holds .rcp true [sum] r ∧
          (Softmax.single .mul).gives [w,r] (if e%2 = 0 then lo else hi) ∧
          Softmax.convert.gives [hi,lo] z := by
  obtain ⟨seg,atPos⟩ := path H ht hz hp hi hpos
  have link := stored H.book.input.decode b.hg hl (by omega : e/2 < 64)
  obtain ⟨ev,z,hw,hev,hw',norm⟩ := Normalize.staged H ht hz seg atPos he link
  refine ⟨ev,z,hw,hev,hw',fun w h hf hu => ?_⟩
  obtain ⟨r,a,b,hg,hm,hc⟩ := norm w h
  have hr := Normalize.factor (read_sum (x:=x) (i:=i) hs) hg
  rw [test hf hu,ite_eq_right (by decide : (1:Nat) ≠ 0)] at hr
  rw [Nat.mod_eq_of_lt hr.1] at hm
  exact ⟨r,a,b,hr,hm,hc⟩

#print axioms History.normalize

end Lachesis.FA4.Out
