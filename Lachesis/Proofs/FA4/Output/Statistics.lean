import Proofs.FA4.Output.Statistics.Path

/-! # The final statistics exchange

The two adjacent stores publish the sum and saved reference of the same row.
For each word use the exchange's actual reads-from edge, then invert the
correction lane's load to recover the destination register.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow Stats
open Lachesis.FA4.Matrix (Block Correction)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {x : ThreadTape d runs t} {y : ThreadTape d runs u}
  {rows rows' : List Cut.Row} {inspect : Cut.Inspection}
  {c i n : Nat} {b : Block ℓ c} {s : Row}

namespace Statistics

private theorem exchange (H : History d f G)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hp' : Cut.Page inspect f y rows') (hc : t.1 = u.1)
    {slot : Cell ℓ} (hw : slot.Uses t true) (hr : slot.Uses u false)
    {extra : Bool} (hi : i < (runs t).length) (hpos : f.pos t i = slot.point true)
    (hs : slot.point true = b.afterKey (write extra))
    (hl : slot.point false = b.afterKey (Normalize.start b.g + extra.toNat))
    (hv : (x.st i).regs (source d extra) = some n) (hn : n < 2^32) :
    ∃ j dst addr, j < (runs u).length ∧ f.pos u j = b.afterKey (Normalize.start b.g + extra.toNat) ∧
      d.body[Normalize.start b.g + extra.toNat]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) ∧
      (y.st (j+1)).regs dst = some n := by
  obtain ⟨adr,hst⟩ := store_line H.book.input.decode extra
  have hpc : (x.st i).pc = write extra := by rw [Softmax.location hp hi,hpos,hs]; rfl
  rw [← hpc] at hst
  have hi' := List.getElem?_eq_getElem hi
  obtain ⟨z,hwrec⟩ := H.statistics.record hi' hw hpos
  have step := x.step hi'
  have hs' := took hst rfl step.fault step
  rw [hwrec] at hs'
  have hzn : z = n := (hs'.stored hv).trans (Nat.mod_eq_of_lt hn)
  subst n
  obtain ⟨w,hew⟩ := H.matrix.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨four t.1 slot.addr,.write .weak z⟩) hi' (by rw [hwrec]; rfl)
  have hit : Hit f G t slot true w := ⟨hw,⟨_,_,hi,hpos,hew⟩,_,z,hew⟩
  obtain ⟨j,hj,hjpos⟩ := H.reached (H.statistics.prior hr)
  have hj' := List.getElem?_eq_getElem hj
  obtain ⟨v,hrrec⟩ := H.statistics.record hj' hr hjpos
  obtain ⟨r,her⟩ := H.matrix.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨four u.1 slot.addr,.read .weak .ret v⟩) hj' (by rw [hrrec]; rfl)
  have hit' : Hit f G u slot false r := ⟨hr,⟨_,_,hj,hjpos,her⟩,_,v,her⟩
  have hv' : v = .num z := by
    simpa [Exec.rv,Exec.wv,Exec.acc?,her,hew,Op.rv?] using
      (H.statistic_rf hit hit' hc (by simp [Exec.wv,Exec.acc?,hew]) hn).2
  subst v
  obtain ⟨dst,addr,hld⟩ := load_line H.book.input.decode b.hg extra
  refine ⟨j,dst,addr,hj,hjpos.trans hl,hld,?_⟩
  have hpc' : (y.st j).pc = Normalize.start b.g + extra.toNat := by
    rw [Softmax.location hp' hj,hjpos,hl]; rfl
  rw [← hpc'] at hld
  have step' := y.step hj'
  have hl' := took hld rfl step'.fault step'
  rw [hrrec] at hl'
  exact hl'.received.trans (congrArg some (Nat.mod_eq_of_lt hn))

end Statistics

open Statistics

theorem Invariant.statistics (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hz : b.z+1 = keys ℓ) :
    ∃ (u : Thread ℓ) (y : ThreadTape d runs u) (rows' : List Cut.Row),
    Correction c u ∧ u.2.val%128 = t.2.val%128 ∧
    Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f y rows' ∧
    ∃ i j d₁ d₂ addr₁ addr₂,
      i < (runs u).length ∧ f.pos u i = b.afterKey (Normalize.start b.g) ∧
      d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁) ∧
      (y.st (i+1)).regs d₁ = some s.sum ∧
      j < (runs u).length ∧ f.pos u j = b.afterKey (Normalize.start b.g+1) ∧
      d.body[Normalize.start b.g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] addr₂) ∧
      (y.st (j+1)).regs d₂ = some s.m := by
  obtain ⟨u,hu,hr⟩ := H.matrix.of_cta t (256+t.2.val%128) (by omega)
  have ht : Correction c u := ⟨(congrArg Fin.val hu).trans h.lane.cta,by omega⟩
  obtain ⟨y,rows',hp'⟩ := H.book.pages u
  refine ⟨u,y,rows',ht,by omega,hp',?_⟩
  have ht' : t.2.val < 256 := by have := h.lane.group; have := b.hg; omega
  have hc : t.1 = u.1 := hu.symm
  let slot := fun extra => (⟨b.tile,keys ℓ,t.2,extra,(keys_range ℓ).1,le_rfl,fun _ => rfl,ht'⟩ : Cell ℓ)
  have hw (z) : (slot z).Uses t true := ⟨by rw [h.lane.cta]; exact b.ht,rfl⟩
  have hl (z) : (slot z).Uses u false :=
    ⟨by rw [ht.cta]; exact b.ht,hr⟩
  have pos (z) : (slot z).point true = b.afterKey (write z) := by
    simp [slot,Cell.point,Cell.request,Block.afterKey,Statistics.write,hz,Request.pc]
  have pos' (z) : (slot z).point false = b.afterKey (Normalize.start b.g + z.toNat) := by
    simp [slot,Cell.point,Cell.request,Block.afterKey,Normalize.start,hz,Request.pc,h.lane.group]
  obtain ⟨i,hi,hpi⟩ := H.reached (H.statistics.prior (hw false))
  obtain ⟨j,hj,hpj⟩ := H.reached (H.statistics.prior (hw true))
  have hij := Block.adjacent hi hj (hpi.trans (pos false)) (hpj.trans (pos true))
  subst j
  obtain ⟨_,_,-,rowCalc⟩ := h.softmax
  have hreg := before_store H hp h.lane hz rowCalc.exit hi (hpi.trans (pos false))
  have keep : (x.st (i+1)).regs (source d true) = (x.st i).regs (source d true) := by
    obtain ⟨_,hs⟩ := store_line H.book.input.decode false
    obtain ⟨_,_,he,-,-,keep⟩ := x.next hj
    rw [Softmax.location hp hi,hpi,pos] at he
    cases he.symm.trans hs
    exact keep _ (by simp [Warp.writesOf])
  obtain ⟨_,_,hs⟩ := rowCalc.total
  obtain ⟨p,d₁,a,hp₁,he₁,hd₁,hu₁⟩ := exchange H hp hp' hc (hw false) (hl false) hi hpi
    (pos false) (pos' false) (hreg false) (AluOp.gives_f32_lt hs)
  obtain ⟨q,d₂,a',hp₂,he₂,hd₂,hu₂⟩ := exchange H hp hp' hc (hw true) (hl true) hj hpj
    (pos true) (pos' true) (keep.trans (hreg true)) (h.maximum H hv hp).1.1
  exact ⟨p,q,d₁,d₂,a,a',hp₁,he₁,hd₁,hu₁,hp₂,he₂,hd₂,hu₂⟩

#print axioms Invariant.statistics

end Lachesis.FA4.Out
