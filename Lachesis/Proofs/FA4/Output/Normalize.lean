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

private theorem path (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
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
  have hij : i < j := by
    apply (f.lt hi hj).mp
    rw [hpos,he]
    exact .inr ⟨rfl,.inr ⟨rfl,by simp [Block.afterKey,width,Staging.Op.pc,start,Stats.Request.pc]⟩⟩
  obtain ⟨hle,hpc,hseg⟩ := x.span (a := start b.g) (n := width b.g)
    (straight H.book.input.decode b.hg) hij hj (by rw [Softmax.location hp hi,hpos]; rfl)
    (fun k hk => by rw [Softmax.location hp hj,he]; simp only [Block.afterKey]; omega)
  refine ⟨hseg,fun k hk => ⟨by omega,?_⟩⟩
  rw [Block.between hp hj hpos he (by omega) (by omega),hpc _ hk.le]

private theorem vector (H : History d f G) (ht : Matrix.Correction c u)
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
  obtain ⟨-,es,hes,-,hw⟩ := rec₀
  obtain ⟨z,hz⟩ := hw k hk
  have he : r.own[0]?.bind (·[k]?) = some
      (.acc ⟨Staging.word u.1 (Staging.vectorBase u.2 b.g j) k,.write .weak z⟩) := by
    rw [hes]; exact hz
  obtain ⟨ev,hev⟩ := H.matrix.events.own_of hr he
  exact ⟨ev,z,_,⟨tile,ht.group,b.hg,hj,hk,⟨_,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hev⟩,
    _,_,hev⟩,by simp [Exec.wv,Exec.acc?,hev],he⟩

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
  have link := stored H.book.input.decode b.hg hl (by omega : e/2 < 64)
  rw [show e/2/4 = e/8 by omega,show e/2%4 = e%8/2 by omega] at link
  obtain ⟨v,hv,hz'⟩ := seg.store link hr arr
  obtain ⟨y,hy,hy',eq⟩ := pair_word hv
  have hzy : z = y := hz'.trans eq
  rw [hzy] at hev
  refine ⟨ev,y,hw,hev,hy',?_⟩
  intro w hw hf hu
  have pLd := atPos (load b.g (e/16)) (by
    simp [load,Lane.pc,start,width,Staging.Op.pc,Stats.Request.pc]
    omega)
  apply scalar H ht hz he hw _ hs hf hu hy
  rw [pLd.2]
  simp [Block.afterKey,Block.lane,Lane.site,Lane.pc,load,start,Stats.Request.pc]
  omega

#print axioms History.normalize

end Lachesis.FA4.Out
