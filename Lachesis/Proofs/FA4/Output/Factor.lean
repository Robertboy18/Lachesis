import Proofs.FA4.Output.Exchange
import Proofs.FA4.Output.Soft
import Proofs.Kit.Value.Scalar

/-! # The rescale factor received by the correction lane

The peeled block has no exchange. In every subsequent round the store
immediately follows the selection. The word goes to just one correction
lane, whose register contains the same 32 bits after the load.
-/

namespace Lachesis.FA4.Out

open Lachesis.Flow Lachesis.Front Stats Softmax

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c i m old prev a n sum w : Nat} {b : Matrix.Block ℓ c}
  {S P : Nat → Nat} {x : ThreadTape d runs t}

private def exchangeCode (d : KDecoded) : Bool :=
  ((code d false)[Graph.factor+1]?.any fun line => match line with
    | (none,.st .weak (.sp .shared) 4 _ [.reg 2853]) => true
    | _ => false) &&
  (List.range 2).all fun g => d.body[3563+225*g]?.any fun line => match line with
    | (none,.ld .weak (.sp .shared) 4 [_] _) => true
    | _ => false

private theorem exchange_code (hd : decodeKernelText text = .ok d) {g : Nat} (hg : g < 2) :
    (∃ addr, (code d false)[Graph.factor+1]? =
      some (none,.st .weak (.sp .shared) 4 addr [.reg 2853])) ∧
    (∃ dst addr, d.body[3563+225*g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr)) := by
  have h : (decodeKernelText text).toOption.map exchangeCode = some true := by native_decide
  rw [hd] at h
  simp only [Except.toOption,Option.map_some,Option.some.injEq,exchangeCode,
    Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨l,hl,h₁⟩,rest⟩ := h
  obtain ⟨r,hr,h₂⟩ := rest g hg
  clear hd rest
  constructor
  · rw [hl]
    split at h₁
    · exact ⟨_,rfl⟩
    · exact (Bool.false_ne_true h₁).elim
  · rw [hr]
    split at h₂
    · exact ⟨_,_,rfl⟩
    · exact (Bool.false_ne_true h₂).elim

theorem Softmax.Center.width {p : Bool} (h : Center p n S old m a i) : a < 2^32 := by
  obtain ⟨_,_,_,-,h,-⟩ := h
  split at h
  · rw [h.2.2.1]; norm_num
  obtain ⟨_,y,z,-,-,hz,_,rfl,_⟩ := h
  change (if threshold.apply [y,0xc1000000] = 0 then z else 0x3f800000) < 2^32
  split
  · exact hz.1
  · norm_num

/-- The same statement refers to the selected factor and to the word
read at the matching correction point. It can be used with any page of
that lane on this profile. -/
def Factor (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (hb : Matrix.Soft b t) (a : Nat) : Prop :=
  if hz : b.z = 0 then a = 0x3f800000 else
    let slot : Cell ℓ := ⟨b.tile,b.z,t.2,false,Nat.pos_of_ne_zero hz,b.hz.le,by simp,
      by have := hb.group; have := b.hg; omega⟩
    ∃ x y u j dst addr,
      Hit f G t slot true x ∧ Hit f G u slot false y ∧ t.1 = u.1 ∧
      G.wv x = .num a ∧ (∀ l, G.In y l → G.rf x l y) ∧ G.rv y = .num a ∧
      j < (runs u).length ∧ f.pos u j = slot.point false ∧
      d.body[(slot.point false).pc]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) ∧
      ∀ {inspect rows} {v : ThreadTape d runs u}, Cut.Page inspect f v rows →
        (v.st (j+1)).regs dst = some a

theorem History.factor (H : History d f G) (hb : Matrix.Soft b t) (v : Visit b f x i)
    (h : Computed b f x i S old prev m a n sum w P) : Factor d f G hb a := by
  have ha := h.center.width
  unfold Factor
  split
  next hz =>
    obtain ⟨_,_,_,-,hs,-⟩ := h.center
    rw [ite_eq_left (by simp [hz])] at hs
    exact hs.2.2.1
  next hz =>
    intro slot
    have he : (b.z == 0) = false := by simp [hz]
    have ht : t.2.val < 256 := by have := hb.group; have := b.hg; omega
    have hw : slot.Uses t true := ⟨by rw [hb.cta]; exact b.ht,rfl⟩
    have hs : slot.point true = b.atKey (first false+(Graph.factor+1)) := by
      simp only [slot,Cell.point,Cell.request,Request.pc,beq_eq_false_iff_ne.mpr b.hz.ne,
        ↓reduceIte,Bool.false_eq_true]
      rfl
    obtain ⟨⟨addr,hst⟩,⟨dst,src,hld⟩⟩ := exchange_code H.book.input.decode (show t.2.val/128 < 2 by omega)
    have hk : Graph.factor+1 < width (b.z == 0) := by rw [he]; decide
    have hlen : i+(Graph.factor+1) < (runs t).length := (Nat.add_lt_add_left hk i).trans v.before
    have hpos : f.pos t (i+(Graph.factor+1)) = slot.point true := by
      rw [v.atPos _ hk.le,he,hs]
    have hg := List.getElem?_eq_getElem hlen
    obtain ⟨j,hj⟩ := H.statistics.record hg hw hpos
    have hpath := v.path
    rw [he] at hpath
    have hv := x.step hg
    have tookSt := took (hpath.line hst) rfl hv.fault hv
    rw [hj] at tookSt
    have eq : j = a := by
      have hreg : (x.st (i+(Graph.factor+1))).regs 2853 = some a := by
        rw [← Nat.add_assoc]
        exact h.register.mul he
      rw [tookSt.stored hreg,Nat.mod_eq_of_lt ha]
    subst j
    obtain ⟨e,hwe⟩ := H.matrix.events.own_of (k := 0) (j := 0)
      (x := .acc ⟨four t.1 slot.addr,.write .weak a⟩) hg (by rw [hj]; rfl)
    have hit : Hit f G t slot true e := ⟨hw,⟨_,_,hlen,hpos,hwe⟩,_,a,hwe⟩
    obtain ⟨u,hc,hu⟩ := H.matrix.of_cta t (256+t.2.val%128) (by omega)
    have hr : slot.Uses u false := ⟨by rw [hc]; exact hw.1,hu⟩
    obtain ⟨j,hj',hp⟩ := H.reached (H.statistics.prior hr)
    have hr' := List.getElem?_eq_getElem hj'
    obtain ⟨z,hey⟩ := H.statistics.record hr' hr hp
    obtain ⟨y,hy⟩ := H.matrix.events.own_of (k := 0) (j := 0)
      (x := .acc ⟨four u.1 slot.addr,.read .weak .ret z⟩) hr' (by rw [hey]; rfl)
    have hit' : Hit f G u slot false y := ⟨hr,⟨_,_,hj',hp,hy⟩,_,z,hy⟩
    have hwv : G.wv e = .num a := by simp [Exec.wv,Exec.acc?,hwe]
    obtain ⟨rf,rv⟩ := H.statistic_rf hit hit' hc.symm hwv ha
    have hz' : z = .num a := by simpa [Exec.rv,Exec.acc?,hy,Op.rv?] using rv.trans hwv
    subst z
    have hpc : (slot.point false).pc = 3563+225*(t.2.val/128) := by
      simp [slot,Cell.point,Cell.request,Request.pc,b.hz.ne]
    rw [← hpc] at hld
    refine ⟨e,y,u,j,dst,src,hit,hit',hc.symm,hwv,rf,rv.trans hwv,hj',hp,hld,?_⟩
    intro inspect rows x' hp'
    have hcode : ((ℓ.prog d).env u).code[(x'.st j).pc]? =
        some (none,.ld .weak (.sp .shared) 4 [dst] src) := by
      rw [location hp' hj',hp]
      exact hld
    have htape := x'.step hr'
    have tookLd := took hcode rfl htape.fault htape
    rw [hey] at tookLd
    exact tookLd.received.trans (congrArg some (Nat.mod_eq_of_lt ha))

#print axioms History.factor

end Lachesis.FA4.Out
