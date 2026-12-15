import Proofs.SealKV.Arithmetic
import Proofs.SealKV.Memory
import Proofs.Kit.Flow.Private

/-!
Each active lane owns eight consecutive output bytes. The output view
is disjoint from the initialized bytes the merge reads.
-/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

def OutputByte (ℓ : KLaunch) (l : Loc) : Prop :=
  ∃ j < 256 * rows ℓ, ℓ.allocLoc 1 (output ℓ + j) = some l

def Own (ℓ : KLaunch) (t : Thread ℓ) (l : Loc) : Prop :=
  splitRow ℓ (row t) ∧ ∃ j < 8, ℓ.allocLoc 1 (8 * linear t + output ℓ + j) = some l

def ReadOnly (ℓ : KLaunch) (d : KDecoded) (l : Loc) : Prop :=
  ℓ.init d l ≠ .leftover ∧ ¬OutputByte ℓ l

theorem Own.output {t : Thread ℓ} {l : Loc} (h : Own ℓ t l) : OutputByte ℓ l := by
  obtain ⟨hs,j,hj,hl⟩ := h
  have hr := hs.1
  have he := row_lane t
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  refine ⟨8 * linear t + j, by omega, ?_⟩
  rw [show SealKV.output ℓ + (8 * linear t + j) = 8 * linear t + SealKV.output ℓ + j by omega]
  exact hl

theorem Own.unique (hc : Contract ℓ d sh) {t u : Thread ℓ} {l : Loc}
    (ht : Own ℓ t l) (hu : Own ℓ u l) : t = u := by
  obtain ⟨_,j,hj,ht⟩ := ht
  obtain ⟨_,k,hk,hu⟩ := hu
  have he := KLaunch.allocLoc_inj ht hu
  exact linear_injective hc (by omega)

theorem Own.apart {t : Thread ℓ} {l : Loc} (h : Own ℓ t l) : ¬ReadOnly ℓ d l :=
  fun h' => h'.2 h.output

theorem readOnly_param {l : Loc} (h : d.ParamByte l) : ReadOnly ℓ d l := by
  refine ⟨h.init ℓ,?_⟩
  obtain ⟨q,_,b,_,rfl⟩ := h
  rintro ⟨j,_,hj⟩
  obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte hj
  cases he

theorem readOnly_written (hc : Contract ℓ d sh) {p k a : Nat} {l : Loc}
    (hmem : p ≤ a ∧ a < p+k) (hw : ℓ.Written p k) (h : ℓ.allocLoc 1 a = some l)
    (ha : Apart (output ℓ) (256 * rows ℓ) p k) : ReadOnly ℓ d l := by
  refine ⟨hw.init hc.admits hmem h,?_⟩
  rintro ⟨j,hj,h'⟩
  have he := KLaunch.allocLoc_inj h h'
  rcases ha with ha | ha <;> omega

/-- The thread proof needs parameter values and the host's initial words
at noncoherent reads of the read-only buffers. -/
structure Reads (ℓ : KLaunch) (d : KDecoded) (r : StepOut Loc) : Prop where
  params : Flow.Inputs ℓ d r
  input : ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .nc v⟩ ∈ st →
    ∀ a n w, Loaded fp.length v n → 0 < fp.length →
      (∀ j l, fp[j]? = some l → ℓ.allocLoc 1 (a+j) = some l) →
      (∀ l ∈ fp, ¬OutputByte ℓ l) → ℓ.Holds a fp.length w → n = w % 256 ^ fp.length

/-- Reads use the read-only buffers. Writes require a split row and use
the lane's output slice. -/
def Footprint (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) (r : StepOut Loc) : Prop :=
  ∀ st ∈ r.own, ∀ fp (o : Op Empty .thread), Ev.acc ⟨fp,o⟩ ∈ st →
    ∀ l ∈ fp, (o.reads → ReadOnly ℓ d l) ∧ (o.writes → Own ℓ t l)

theorem footprint_empty {t : Thread ℓ} : Footprint ℓ d t ⟨[],[]⟩ := by
  intro st hm
  contradiction

theorem footprint_exit {t : Thread ℓ} : Footprint ℓ d t ⟨[[.exit]],[]⟩ := by
  simp [Footprint]

theorem param_ok (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {ρ : Valuation}
    {i p k al : Nat} (hi : layout[i]? = some (p,k,al)) (hk : 0 < k)
    (hal : al % k = 0) (hval : ρ i = ℓ.arg i) :
    (Access.ordinary (.load (.sp .param) k (.lit p) (some (.var i)))).Ok
      ((ℓ.prog d).env t) ρ (Reads ℓ d) (Footprint ℓ d t) := by
  refine ⟨rfl,?_⟩
  have hm := congrArg (·[i]?) hd.layout
  rw [List.getElem?_map, hi] at hm
  obtain ⟨q,hq,hfields⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨hp,hs,ha⟩ := (by simpa only [Prod.mk.injEq] using hfields : q.base = p ∧ q.size = k ∧ q.align = al)
  have hfit : Fits ρ (some (.var i)) ((ℓ.arg i).field 0 k) := by
    have hb := arg_lt hd hc hi
    simp [Nat.field, Term.eval, hval, Nat.mod_eq_of_lt hb]
  have ht := Flow.Inputs.load (ℓ := ℓ) (d := d) (t := t) (own := fun _ => False)
    (a := .lit p) hq (hd.paramsApart q (List.mem_of_getElem? hq)) hk (by simpa [ha] using hal)
    (Nat.zero_mod _) (by simp [hs]) (by simp [Term.eval,hp]) hfit
  obtain ⟨fp,hfp,hread⟩ := ht
  refine ⟨fp,hfp,fun v n hv hr => ?_⟩
  obtain ⟨hfoot,hv'⟩ := hread v n hv hr.params
  refine ⟨?_,hv'⟩
  intro st hst fp' o he l hl
  obtain ⟨hr',hw⟩ := hfoot st hst fp' o he l hl
  exact ⟨fun h => readOnly_param ((hr' h).resolve_right fun h' => h'.1),fun h => (hw h).elim⟩

theorem subApart {x k p n a m : Nat} (h : Apart x k p n) (hlo : p ≤ a) (hhi : a+m ≤ p+n) :
    Apart x k a m := by rcases h with h | h <;> first | exact .inl (by omega) | exact .inr (by omega)

theorem input_ok (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {ρ : Valuation}
    {a : Term} {vs : List Value}
    (hk : 0 < vs.length)
    (hbuf : ℓ.Buffer (a.eval ρ) (4 * vs.length))
    (hw : ∀ i < vs.length, ℓ.Written (a.eval ρ + 4*i) 4)
    (hal : a.eval ρ % (4 * vs.length) = 0)
    (ha : Apart (output ℓ) (256 * rows ℓ) (a.eval ρ) (4 * vs.length))
    (hknown : ∀ i (hi : i < vs.length) term, vs[i] = some term →
      ℓ.Holds (a.eval ρ + 4*i) 4 (term.eval ρ) ∧ term.eval ρ < 2^32) :
    (Access.input a vs).Ok ((ℓ.prog d).env t) ρ (Reads ℓ d) (Footprint ℓ d t) := by
  obtain ⟨fps,hfps,hget⟩ := elems_buffer (c := t.1.val) (t := t.2.val)
    hc.admits hd.globals (Nat.mul_pos (by decide) hk) hbuf hal
  refine ⟨fps,hfps,fun cs hlen hloaded hr => ⟨?_,?_⟩⟩
  · intro st hst fp o he l hl
    simp only [ncRecord, List.mem_singleton] at hst
    subst st
    obtain ⟨⟨fp',v,n⟩, hzip, heq⟩ := List.mem_map.mp he
    cases heq
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hzip
    obtain ⟨hfp,hcs⟩ := List.getElem?_zip_eq_some.mp hi
    have hi' : i < vs.length := by simpa [← hlen] using (List.getElem?_eq_some_iff.mp hcs).1
    obtain ⟨fp'',hfp',hwidth,hbytes⟩ := hget i hi'
    rw [hfp] at hfp'
    cases hfp'
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have hj4 : j < 4 := by rwa [hwidth] at hj'
    have hsep : Apart (output ℓ) (256 * rows ℓ) (a.eval ρ+4*i) 4 :=
      subApart ha (by omega) (by omega)
    refine ⟨fun _ => readOnly_written hc ⟨by rw [Nat.mul_comm 4 i]; omega,by rw [Nat.mul_comm 4 i]; omega⟩
      (hw i hi') (hbytes j l hj) hsep,?_⟩
    simp [Op.writes]
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simpa using hlen.symm, ?_⟩
    intro i hi hi'
    have hic : i < cs.length := by simpa using hi'
    have hiw : i < vs.length := hi
    obtain ⟨fp,hfp,hwidth,hbytes⟩ := hget i hiw
    let c := cs[i]
    have hload := hloaded c (List.getElem_mem hic)
    intro term hm
    obtain ⟨hword,hwb⟩ := hknown i hi term (by simpa using hm)
    have hmem : Ev.acc ⟨fp,.nc c.1⟩ ∈ (fps.zip cs).map (fun (fp,v,_) => .acc ⟨fp,.nc v⟩) := by
      apply List.mem_map.mpr
      refine ⟨(fp,c),List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hfp,?_⟩),rfl⟩
      simp [c,hic]
    have hval := hr.input _ (by simp [ncRecord]) fp c.1 hmem (a.eval ρ+4*i) c.2
      (term.eval ρ) (by simpa [hwidth] using hload)
      (by simp [hwidth]) (fun j l h => by simpa only [Nat.mul_comm 4 i] using hbytes j l h)
      (fun l hl => by
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
        have hj' : j < 4 := by simpa [hwidth] using (List.getElem?_eq_some_iff.mp hj).1
        have hsep : Apart (output ℓ) (256 * rows ℓ) (a.eval ρ+4*i) 4 :=
          subApart ha (by omega) (by omega)
        exact (readOnly_written hc ⟨by rw [Nat.mul_comm 4 i]; omega,by rw [Nat.mul_comm 4 i]; omega⟩
          (hw i hiw) (hbytes j l hj) hsep).2)
      (by simpa [hwidth] using hword)
    have hv : c.2 = term.eval ρ := by
      rwa [hwidth, Nat.mod_eq_of_lt (by simpa only [show 256^4 = (2^32 : Nat) by norm_num] using hwb)] at hval
    simp only [List.get_eq_getElem,List.getElem_map]
    exact hv.symm

theorem store_ok (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {ρ : Valuation}
    {r : Term} {j : Nat} (ht : splitRow ℓ (row t)) (hj : j = 0 ∨ j = 4)
    (hpos : r.eval ρ = output ℓ + 8 * linear t + j) :
    (Access.ordinary (.store (.sp .global) 4 r)).Ok ((ℓ.prog d).env t) ρ (Reads ℓ d) (Footprint ℓ d t) := by
  refine ⟨trivial,?_⟩
  have hr := ht.1
  have hbound := row_lane t
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  have hj' : j ≤ 4 ∧ j % 4 = 0 := by rcases hj with rfl | rfl <;> decide
  have hb : ℓ.Buffer (r.eval ρ) 4 := KLaunch.Buffer.sub hc.outputBuffer (by omega) (by omega)
  have hal : r.eval ρ % 4 = 0 := by have := hc.outputAlignment; omega
  obtain ⟨fps,hfps,hget⟩ := elems_buffer (c := t.1.val) (t := t.2.val)
    hc.admits hd.globals (m := 1) (k := 4) (by decide) (by simpa using hb) (by simpa using hal)
  obtain ⟨fp,hfp,hwidth,hbytes⟩ := hget 0 (by decide)
  have hn : fps.length = 1 := by
    have hh := hfps
    simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at hh
    obtain ⟨_,_,hmap⟩ := hh
    exact (mapM_getElem? hmap).1
  have hs : fps = [fp] := by
    cases fps with
    | nil => contradiction
    | cons f fs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hfp
      subst f
      have : fs.length = 0 := by simp only [List.length_cons] at hn; omega
      simp [List.length_eq_zero_iff.mp this]
  refine ⟨fp,?_ ,fun n => ?_⟩
  · change (ℓ.env d t.1 t.2).bytes (.sp .global) 4 4 (r.eval ρ) = some fp
    simpa [Env.elems_one,hs] using hfps
  · intro st hst lfp o he l hl
    simp only [List.mem_singleton] at hst
    subst st
    simp only [List.mem_singleton] at he
    cases he
    obtain ⟨b,hb'⟩ := List.mem_iff_getElem?.mp hl
    have hblt : b < 4 := by simpa [hwidth] using (List.getElem?_eq_some_iff.mp hb').1
    constructor
    · intro h
      cases h
    · intro _
      refine ⟨ht,j+b,by omega,?_⟩
      simpa only [hpos,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hbytes b l hb'

end Lachesis.SealKV
