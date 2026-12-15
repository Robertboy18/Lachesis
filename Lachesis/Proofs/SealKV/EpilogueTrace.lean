import Proofs.SealKV.LoopTrace

/-! The reciprocal, two packed BF16 conversions and final stores. -/

namespace Lachesis.SealKV

open Front Flow Origin
open Lachesis.Float (f32 bf16)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {rs : List (StepOut Loc)}
  {x : Tape (env ℓ d t) rs} {i : Nat}

private def epilogue (d : KDecoded) : List Flow.Line := (d.body.drop 215).take 17

private def straight : Flow.Line → Bool
  | (none,.alu ..) | (none,.st .weak ..) => true
  | _ => false

private theorem straight_checked :
    (decodeKernelText text).toOption.any (fun d => (epilogue d).all straight && decide ((epilogue d).length = 17)) =
      true := by native_decide

private theorem epilogue_lines (hdec : decodeKernelText text = .ok d) :
    (epilogue d).all straight = true ∧ (epilogue d).length = 17 := by
  have h := straight_checked
  rw [hdec] at h
  change ((epilogue d).all straight && decide ((epilogue d).length = 17)) = true at h
  exact ⟨(Bool.and_eq_true_iff.mp h).1,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

private theorem calm_no_fault (hd : Decoded d) {s z : State} {r : StepOut Loc}
    (h : Valid (env ℓ d t) s r z) : z.fault = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨g,o,a,b,hline,hm,_⟩ := Warp.step_fault h hf
  have hc := hd.calm _ (List.mem_of_getElem? hline)
  cases o <;> simp [Instr.calm,Instr.mask] at hc hm

private theorem straight_succ {s z : State} {r : StepOut Loc}
    (hd : Decoded d) {l : Flow.Line} (h : Valid (env ℓ d t) s r z)
    (hl : (env ℓ d t).code[s.pc]? = some l) (hst : straight l = true) :
    z.pc = s.pc+1 := by
  obtain ⟨_,g,o,hl',hf⟩ := Warp.stepFacts h
  cases Option.some.inj (hl.symm.trans hl')
  have hpc := hf.pc (calm_no_fault hd h)
  cases g <;> cases o <;> simp [straight,Warp.nextPc,Guard.eval] at hst hpc ⊢
  all_goals omega

private theorem epilogue_end (hdec : decodeKernelText text = .ok d)
    (hexit : Exited (env ℓ d t) (x.st rs.length)) {pc : Nat}
    (hi : x.Live i) (hpc : (x.st i).pc = pc) (hlo : 215 ≤ pc) (hup : pc ≤ 232) :
    i+(233-pc) = rs.length ∧ ∀ k ≤ 232-pc, x.Live (i+k) ∧ (x.st (i+k)).pc = pc+k := by
  change (env ℓ d t).code[(x.st rs.length).pc]? = none at hexit
  have hd := Decoded.of hdec
  have hlines := epilogue_lines hdec
  have visits : ∀ k ≤ 232-pc, x.Live (i+k) ∧ (x.st (i+k)).pc = pc+k := by
    intro k hk
    induction k with
    | zero => exact ⟨hi,hpc⟩
    | succ k ih =>
      obtain ⟨hk',hc⟩ := ih (by omega)
      have hj : pc+k-215 < (epilogue d).length := by rw [hlines.2]; omega
      let l := (epilogue d)[pc+k-215]
      have hl : (env ℓ d t).code[(x.st (i+k)).pc]? = some l := by
        rw [hc]
        have hh := List.getElem?_eq_getElem hj
        simp only [epilogue,List.getElem?_take_of_lt (show pc+k-215 < 17 by simpa only [hlines.2] using hj),
          List.getElem?_drop,show 215+(pc+k-215) = pc+k by omega] at hh
        exact hh
      have ht : i+k < rs.length := hk'.1.lt_of_ne (fun h => by
        rw [h,hexit] at hl
        cases hl)
      have hv := x.step (List.getElem?_eq_getElem ht)
      have he := straight_succ hd hv hl (List.all_eq_true.mp hlines.1 _ (List.getElem_mem hj))
      have hff := calm_no_fault hd hv
      rw [hc] at he
      refine ⟨⟨by omega,?_⟩,?_⟩
      · rwa [show i+(k+1) = i+k+1 by omega]
      · simpa only [Nat.add_assoc] using he
  refine ⟨?_,visits⟩
  obtain ⟨hl,he⟩ := visits _ (Nat.le_refl (232-pc))
  have hlast : (env ℓ d t).code[(x.st (i+(232-pc))).pc]? = some (none,.exit) := by
    rw [he,show pc+(232-pc) = 232 by omega]
    exact hd.exit
  have hlt : i+(232-pc)<rs.length := hl.1.lt_of_ne (fun h => by
    rw [h,hexit] at hlast
    cases hlast)
  obtain ⟨_,hstep⟩ := valid_exit hlast (x.step (List.getElem?_eq_getElem hlt))
  have hs'' : Exited (env ℓ d t) (x.st (i+(232-pc)+1)) := by
    rw [hstep]
    exact List.getElem?_eq_none (Nat.le_refl _)
  have he' : i+(232-pc)+1 = rs.length := by
    apply le_antisymm (by omega)
    by_contra! h
    have bad := x.step (List.getElem?_eq_getElem h)
    change (env ℓ d t).code[(x.st (i+(232-pc)+1)).pc]? = none at hs''
    unfold Valid at bad
    rw [hs''] at bad
    exact bad
  omega

/-- Either store PC can occur only once on a complete tape. -/
theorem store_index (hdec : decodeKernelText text = .ok d)
    (hexit : Exited (env ℓ d t) (x.st rs.length)) (hi : i < rs.length)
    (hpc : (x.st i).pc = 227 ∨ (x.st i).pc = 231) :
    i+(233-(x.st i).pc) = rs.length := by
  have hlo : 215 ≤ (x.st i).pc := by omega
  have hhi : (x.st i).pc ≤ 232 := by omega
  exact (epilogue_end hdec hexit (x.live_of_lt hi) rfl hlo hhi).1

private theorem epilogue_segment (hdec : decodeKernelText text = .ok d)
    (hexit : Exited (env ℓ d t) (x.st rs.length)) (hi : x.Live i) (hpc : (x.st i).pc = 215) :
    Segment x i (epilogue d) ∧ i+18 = rs.length ∧ ∀ j ≤ 17, (x.st (i+j)).pc = 215+j := by
  have hlen := (epilogue_lines hdec).2
  obtain ⟨hend,hs⟩ := epilogue_end hdec hexit hi hpc (by decide) (by decide)
  refine ⟨⟨by rw [hlen]; exact (hs 17 (by decide)).1,?_⟩,hend,fun j hj => (hs j hj).2⟩
  intro k z hz
  have hk := (List.getElem?_eq_some_iff.mp hz).1
  rw [hlen] at hk
  rw [(hs k (by omega : k ≤ 232-215)).2]
  change d.body[215+k]? = some z
  simpa only [epilogue,List.getElem?_take_of_lt hk,List.getElem?_drop] using hz

private def gtZero : AluOp := .fsetp ⟨false,false,true,false⟩ f32 false 1
private def division : AluOp := .flt .div f32 1 .rn false false
private def multiply : AluOp := .flt .mul f32 1 .rn false false
private def l : Origin := .source 0 (.reg 51)
private def reciprocal : Origin := .alu division [.source 0 (.imm 0x3f800000),l]
private def inverse : Origin :=
  .alu .selp [reciprocal,.source 0 (.imm 0),.alu gtZero [l,.source 0 (.imm 0)]]

private def normalized (e : Fin 4) : Origin := .alu multiply [.source 0 (.reg (accumReg e)),inverse]
private def cvtOffset (g : Fin 2) : Nat := 11+4*g.val
private def outputReg (g : Fin 2) : Nat := if g = 0 then 192 else 195
private def columns (g : Fin 2) : List Origin :=
  [normalized ⟨2*g.val+1,by omega⟩,normalized ⟨2*g.val,by omega⟩]

private def epiCheck (d : KDecoded) (g : Fin 2) : Bool :=
  let code := epilogue d
  computes code (tables (fun _ => false) code) (cvtOffset g) outCvt (columns g) &&
  result code (cvtOffset g) == .source ((cvtOffset g)+1) (.reg (outputReg g)) &&
  code[cvtOffset g+1]? == some (none,.st .weak (.sp .global) 4 (.disp 189 64 (4*g.val)) [.reg (outputReg g)])

private theorem epi_checked :
    (decodeKernelText text).toOption.any (fun d => (List.finRange 2).all (epiCheck d)) = true := by
  native_decide

private theorem epi_at (hdec : decodeKernelText text = .ok d) (g : Fin 2) : epiCheck d g = true := by
  have h := epi_checked
  rw [hdec] at h
  exact List.all_eq_true.mp (show (List.finRange 2).all (epiCheck d) = true from h) g (by simp)

private theorem f32_gt_zero {a p : Nat} (ha : (f32.ex false a).fin = true) (h : gtZero.gives [a,0] p) :
    p = if 0 < ((f32.ex false a).toRat : ℝ) then 1 else 0 := by
  have hz : f32.ex false 0 = .num false 0 1 (-149) := rfl
  obtain ⟨t,ht⟩ := Float.Fmt.decode_fin ha
  let s := (f32.model a).signBit
  let n := t.sig.natAbs
  let q := t.exp-t.frac
  have hd : f32.ex false a = .num s n 1 q := by rw [Float.Fmt.ex,ht]; rfl
  have he := Float.over_rat s n (min_le_left q (-149))
  have hgt : (0:ℤ) < Float.Ex.over s n 1 (q-min q (-149)) ↔ 0 < ((f32.ex false a).toRat : ℝ) := by
    rw [hd,he,mul_pos_iff_of_pos_right (by positivity)]
    exact Int.cast_pos.symm
  have hp : p = gtZero.apply [a,0] := determined rfl h
  rw [hp]
  simp only [gtZero,AluOp.apply,hd,hz,Float.Ex.cmp,Float.Ex.over,Float.Rel.holds]
  have hz' : Float.Ex.over false 0 1 (-149-min q (-149)) = 0 := by simp [Float.Ex.over]
  have hcmp : (compare (Float.Ex.over s n 1 (q-min q (-149))) 0 = .gt) ↔
      0 < ((Float.Ex.num s n 1 q).toRat : ℝ) := by
    rw [compare_gt_iff_gt,← hd]
    exact hgt
  generalize ht' : compare (Float.Ex.over s n 1 (q-min q (-149))) 0 = o
  cases o <;> simp_all [Float.Ex.over]

private theorem inverse_arithmetic {q : MergeWords} {e : Fin 4} {v : Nat}
    (hq : AtWords e (x.st i) q) (hmass : (f32.ex false q.mass).fin = true)
    (h : Gives x i inverse v) :
    (0 < ((f32.ex false q.mass).toRat : ℝ) → division.gives [1065353216,q.mass] v) ∧
    (¬ 0 < ((f32.ex false q.mass).toRat : ℝ) → v = 0) := by
  obtain ⟨r,z,b,hr,hz,hb,hsel⟩ := h.ternary
  have hz' : z = 0 := hz.imm
  obtain ⟨a,l₁,ha,hl₁,hd⟩ := hr.binary
  obtain ⟨l₂,z₂,hl₂,hz₂,hcmp⟩ := hb.binary
  have ha' : a = 1065353216 := ha.imm
  have hz₂' : z₂ = 0 := hz₂.imm
  have hl₁' : l₁ = q.mass := Option.some.inj ((gives_source.mp hl₁).symm.trans (by simpa [l,TState.val] using hq.2.1))
  have hl₂' : l₂ = q.mass := Option.some.inj ((gives_source.mp hl₂).symm.trans (by simpa [l,TState.val] using hq.2.1))
  rw [ha',hl₁'] at hd
  rw [hz₂',hl₂'] at hcmp
  have hpred := f32_gt_zero hmass hcmp
  have hs : v = if b = 0 then z else r := determined rfl hsel
  rw [hpred,hz'] at hs
  constructor
  · intro h
    have he : v = r := by simpa [h] using hs
    exact he.symm ▸ hd
  · intro h
    simpa [h] using hs

private theorem word_arithmetic {q : MergeWords} {e : Fin 4} {v : Nat} (hq : AtWords e (x.st i) q)
    (hmass : (f32.ex false q.mass).fin = true) (h : Gives x i (normalized e) v) :
    ∃ inv,
      (0 < ((f32.ex false q.mass).toRat : ℝ) → division.gives [1065353216,q.mass] inv) ∧
      (¬ 0 < ((f32.ex false q.mass).toRat : ℝ) → inv = 0) ∧ multiply.gives [q.sum,inv] v := by
  obtain ⟨a,v',ha,hv,hm⟩ := h.binary
  have ha' : a = q.sum := Option.some.inj ((gives_source.mp ha).symm.trans (by simpa [TState.val] using hq.2.2))
  exact ⟨v',(inverse_arithmetic hq hmass hv).1,(inverse_arithmetic hq hmass hv).2,ha' ▸ hm⟩

/-- The selected BF16 word in the record of the epilogue store meets
the numeric budget. The address and final-byte observation are separate
properties of that same record. -/
theorem epilogue_value {sh : Shape} {e : Fin 4} {M : ℝ} {q : MergeWords}
    (h : Replay x sh) (hnumeric : NumericInputs ℓ (row t) (4*lane t+e.val) M)
    (hi : x.Live i) (hpc : (x.st i).pc = 215)
    (hq : AtWords e (x.st i) q)
    (hp : Prefix ℓ (row t) (4*lane t+e.val) (countFor t) q) :
    let g : Fin 2 := ⟨e.val/2,by omega⟩
    let half : Fin 2 := ⟨e.val%2,by omega⟩
    ∃ k r fp z w, (x.st k).pc = 227+4*g.val ∧ rs[k]? = some r ∧
      r = ⟨[[.acc ⟨fp,.write .weak z⟩]],[]⟩ ∧
      (env ℓ d t).elems (.sp .global) 4 1
        ((x.st k).num (env ℓ d t) (.disp 189 64 (4*g.val))) = some [fp] ∧
      z < 2^32 ∧ w = bits z (16*half.val) 16 ∧
      (bf16.ex false w).fin = true ∧
      |((bf16.ex false w).toRat : ℝ) - exactMerge ℓ (row t) (4*lane t+e.val)| ≤
        epsO (countFor t)*max M (1/2^80) + floorO := by
  let g : Fin 2 := ⟨e.val/2,by omega⟩
  let half : Fin 2 := ⟨e.val%2,by omega⟩
  obtain ⟨hseg,hend,hpcs⟩ := epilogue_segment h.decode h.exit hi hpc
  have he := epi_at h.decode g
  simp only [epiCheck,Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨⟨hc,hr⟩,hst⟩ := he
  obtain ⟨z,hword,hg⟩ := hseg.result hc
  rw [hr] at hword
  obtain ⟨u,v,hu,hv,hpack⟩ := hg.binary
  let m := if half = 0 then v else u
  have hnorm : Gives x i (normalized e) m := by
    fin_cases e
    all_goals first | exact hv | exact hu
  obtain ⟨hmass,hpos⟩ := mass_positive h.contract h.split hnumeric hp
  obtain ⟨inv,hinv,hzero,hmul⟩ := word_arithmetic hq hmass hnorm
  obtain ⟨w,hb,hfin,herr⟩ := merge_word_error h.contract h.split hnumeric hp
    (fun hm => hzero (fun he => (hpos.mp he) hm)) (fun hm => hinv (hpos.mpr hm)) hmul
  obtain ⟨hzw,hbits⟩ := packed_round half hpack hb
  have hs : (env ℓ d t).code[(x.st (i+(cvtOffset g+1))).pc]? =
      some (none,.st .weak (.sp .global) 4 (.disp 189 64 (4*g.val)) [.reg (outputReg g)]) := hseg.line hst
  have hi' : i+(cvtOffset g+1) < rs.length := by unfold cvtOffset; have := g.isLt; omega
  let r := rs[i+(cvtOffset g+1)]
  have hget : rs[i+(cvtOffset g+1)]? = some r := List.getElem?_eq_getElem hi'
  obtain ⟨fps,ns,he',hvals,hr',_⟩ := valid_stv hs (x.step hget)
  have hz : (x.st (i+(cvtOffset g+1))).regs (outputReg g) = some z :=
    gives_source.mp (hword z |>.mpr rfl)
  rw [show ([Src.reg (outputReg g)] : List (Src Nat)).mapM
    ((x.st (i+(cvtOffset g+1))).val (env ℓ d t)) = some [z] by simp [TState.val,hz]] at hvals
  cases Option.some.inj hvals
  have he'' := he'
  rw [List.length_singleton,Env.elems_one] at he''
  obtain ⟨fp,hfp,hh⟩ := Option.map_eq_some_iff.mp he''
  subst fps
  have hpc' := hpcs (cvtOffset g+1) (by have := g.isLt; unfold cvtOffset; omega)
  refine ⟨i+(cvtOffset g+1),r,fp,z,w,?_,
    hget,?_ ,he',hzw,hbits.symm,hfin,herr⟩
  · exact hpc'.trans (by unfold cvtOffset; omega)
  · change r = ⟨[[.acc ⟨fp,.write .weak (z % 2^32)⟩]],[]⟩ at hr'
    rwa [Nat.mod_eq_of_lt hzw] at hr'

#print axioms epilogue_value

end Lachesis.SealKV
