import Proofs.SealKV.Ownership

/-! Interpreting the register terms at cuts in the decoded merge. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

def countFor (t : Thread ℓ) : Nat := pieceCount ℓ (headRow ℓ (row t))
def warpFor (t : Thread ℓ) : Nat := firstWarp ℓ (headRow ℓ (row t))
def mainCount (t : Thread ℓ) : Nat := countFor t / 4 * 4

def limit (t : Thread ℓ) (tail : Bool) : Nat := if tail then countFor t else mainCount t
def slotBase (t : Thread ℓ) (p : Nat) (tail : Bool) : Nat :=
  2 * (warpFor t + p) + if tail then 0 else 4

def vals (t : Thread ℓ) (p : Nat := 0) (tail : Bool := false) (j : Nat := 0) : Valuation
  | 10 => t.1.val
  | 11 => t.2.val
  | 12 => row t
  | 13 => lane t
  | 14 => batch ℓ (row t)
  | 15 => remRow ℓ (row t)
  | 16 => kvHead ℓ (row t)
  | 17 => query ℓ (row t)
  | 18 => cacheSlot ℓ (batch ℓ (row t))
  | 19 => lengthWord ℓ (batch ℓ (row t))
  | 20 => warpFor t
  | 21 => countFor t
  | 22 => firstParity ℓ (headRow ℓ (row t))
  | 23 => p
  | 24 => slotBase t p tail
  | 25 => ofInt 32 ((p : Int) - limit t tail)
  | 26 => ℓ.word (lseAddr ℓ (row t) (p+j))
  | 27 => countFor t % 4
  | i => ℓ.arg i

theorem holds_arrival {ρ ρ' : Valuation} {s : State} {b : Bank}
    {regs : Bindings} {pc : Nat} {sub : List (Nat × Term)}
    (ha : arrives pc regs sub s.pc b) (hb : Holds ρ b s)
    (he : ∀ i, i ≠ 26 → ((bindTo sub i).eval ρ) = ρ' i) :
    s.pc = pc ∧ Holds ρ' (bank regs) s := by
  simp only [arrives,Bool.and_eq_true,beq_iff_eq] at ha
  exact ⟨ha.1,hb.realizes (fun i hi => he i (by simpa using hi)) ha.2⟩

theorem arrival_same {t : Thread ℓ} {p : Nat} {tail : Bool} {j j' : Nat} {s : State} {b : Bank}
    {regs : Bindings} {pc : Nat} (ha : arrives pc regs [] s.pc b) (hb : Holds (vals t p tail j) b s) :
    s.pc = pc ∧ Holds (vals t p tail j') (bank regs) s := by
  apply holds_arrival ha hb
  intro i hi
  change vals t p tail j i = vals t p tail j' i
  unfold vals
  split <;> simp_all

theorem value_arg (t : Thread ℓ) (p : Nat) (tail : Bool) (j i : Nat) (hi : i < 10) :
    vals t p tail j i = ℓ.arg i := by
  unfold vals
  split <;> omega

theorem val_start (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) :
    Holds (vals t) (bank startBank) ((ℓ.prog d).env t).start := by
  have ht : t.2.val < 256 := by simpa [KLaunch.nthreads,hc.block] using t.2.isLt
  have hct : t.1.val < ℓ.grid.1 := by simpa [KLaunch.nctas,hc.grid] using t.1.isLt
  have hinit (r : Nat) := (ℓ.kenv d t.1 t.2).initial r
  apply holds_bank
  intro z hz
  simp only [startBank,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;>
    refine ⟨_,?_,fits_term.mpr rfl⟩ <;>
    change (ℓ.env d t.1 t.2).initial _ = _ <;>
    rw [hinit,hd.sregs] <;>
    simp [sregOf,pos,coord,KLaunch.env_tid,Nat.mod_eq_of_lt hct,hc.block,Nat.mod_eq_of_lt ht,Term.eval,vals,ctaT,tidT]

theorem row_correct (hc : Contract ℓ d sh) (t : Thread ℓ) :
    (rowTest (decide (rows ℓ ≤ row t))).Correct (vals t) := by
  intro z hz
  simp only [rowTest,List.mem_cons,List.not_mem_nil,or_false] at hz
  have ht := linear_lt hc t
  have hr : row t < 2^31 := (Nat.div_le_self _ _).trans_lt ht
  rcases hz with rfl | rfl | rfl
  · simp only [Term.eval, ctaT, tidT, rowT, vals, AluOp.apply]
    rw [show t.1.val * 256 + t.2.val = linear t by simp [linear,Nat.mul_comm]]
    simp only [Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (by omega : linear t < 2^32),
      Nat.shiftRight_eq_div_pow]
    rfl
  · simp only [Term.eval, tidT, laneT, vals, AluOp.apply]
    rw [show 31 = 2^5-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · change (AluOp.setp .ge 32 true).apply [row t,rows ℓ] = _
    rw [setp_s32 hr (rows_lt hc)]
    by_cases h : rows ℓ ≤ row t <;> simp [Cmp.test,h,Term.eval]

theorem groups_eval (hc : Contract ℓ d sh) (t : Thread ℓ) {p tail j} :
    scaledHeads.eval (vals t p tail j) = heads ℓ * group ℓ := by
  simp only [scaledHeads, arg, Term.eval, vals, AluOp.apply, group, heads]
  rw [Nat.mul_comm, Nat.mod_eq_of_lt]
  exact (groups_le hc).trans_lt ((rows_lt hc).trans (by decide))

theorem rem_correct (hc : Contract ℓ d sh) (t : Thread ℓ) :
    Rules.Correct (vals t) [(remainder,remT)] := by
  intro z hz
  simp only [List.mem_singleton] at hz
  subst z
  have he := Nat.div_add_mod (row t) (heads ℓ * group ℓ)
  rw [Nat.mul_comm (heads ℓ * group ℓ)] at he
  have hr : row t < 2^31 := (Nat.div_le_self _ _).trans_lt (linear_lt hc t)
  simp only [remainder,remT,rowT,batchT,Term.eval,vals,AluOp.apply]
  rw [groups_eval hc]
  unfold batch remRow
  rw [Nat.mod_eq_of_lt (by omega : row t / (heads ℓ * group ℓ) * (heads ℓ * group ℓ) < 2^32)]
  rw [← Int.natCast_sub (by omega : row t / (heads ℓ * group ℓ) * (heads ℓ * group ℓ) ≤ row t),
    ofInt_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

def source (ℓ : KLaunch) : LengthSource :=
  if seqLens ℓ = 0 then .host else if slotMap ℓ = 0 then .sequence else .map

theorem lengthTests_correct (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ)
    (live split : Bool)
    (hl : live = true ↔ liveBatch ℓ (batch ℓ (row t)))
    (hs : split = true ↔ 1 < toInt 32 (countFor t)) :
    (lengthTests (source ℓ) live split).Correct (vals t) := by
  have hseq : seqLens ℓ < 2^64 :=
    arg_lt hd hc (show layout[7]? = some (2097152,8,8) by decide)
  have hmap : slotMap ℓ < 2^64 :=
    arg_lt hd hc (show layout[9]? = some (2621440,8,8) by decide)
  intro z hz
  simp only [lengthTests,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl | rfl | rfl) | hz
  · simp only [Term.eval, arg, vals, AluOp.apply, Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]
    change (if ((seqLens ℓ % 2^64 : Nat) : Int) == 0 then 1 else 0) =
      (decide (source ℓ = .host)).toNat
    rw [Nat.mod_eq_of_lt hseq]
    by_cases h : seqLens ℓ = 0 <;> simp [source,h]
    split <;> simp_all
  · have he : (if source ℓ = .host then arg 8 else lengthT).eval (vals t) =
        lengthWord ℓ (batch ℓ (row t)) := by
      split
      next h =>
        have hn : seqLens ℓ = 0 := by
          by_contra hh
          simp only [source,ite_eq_right hh] at h
          split at h <;> contradiction
        simp [lengthWord,hn,arg,Term.eval,vals,hostLen]
      next => rfl
    simp only [Term.eval,AluOp.apply,Cmp.on,Cmp.test,ite_true,he]
    simp only [show toInt 32 1 = 1 by decide,decide_eq_true_eq]
    change (if toInt 32 (lengthWord ℓ (batch ℓ (row t))) < 1 then 1 else 0) = (!live).toNat
    unfold liveBatch at hl
    cases live
    · exact ite_eq_left (by simp at hl; omega)
    · exact ite_eq_right (by simp at hl; omega)
  · simp only [Term.eval,countT,vals,AluOp.apply,Cmp.on,Cmp.test,ite_true]
    simp only [show toInt 32 2 = 2 by decide,decide_eq_true_eq]
    cases split
    · exact ite_eq_left (by simp at hs; omega)
    · exact ite_eq_right (by simp at hs; omega)
  · by_cases hh : source ℓ = .host
    · simp [hh] at hz
    rw [ite_eq_right hh,List.mem_singleton] at hz
    subst z
    have hq : seqLens ℓ ≠ 0 := by intro h; exact hh (by simp [source,h])
    change (if ((slotMap ℓ % 2^64 : Nat) : Int) == 0 then 1 else 0) =
      (decide (source ℓ = .sequence)).toNat
    rw [Nat.mod_eq_of_lt hmap]
    by_cases h : slotMap ℓ = 0 <;> simp [source,hq,h]

theorem count_bounds (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t)) :
    1 < countFor t ∧ warpFor t + countFor t ≤ sh.warps ∧ countFor t < 2^31 := by
  have hw := (hc.pieces _ hs).2
  have hn := hc.warpRange.2
  change warpFor t + countFor t ≤ sh.warps at hw
  have hlt : countFor t < 2^31 := by omega
  have hcount := hs.2.2
  change 1 < toInt 32 (countFor t) at hcount
  rw [toInt_small hlt] at hcount
  exact ⟨by omega,hw,hlt⟩

theorem add32_eq {x y : Nat} (h : x+y < 2^32) : AluOp.apply (.add 32) [x,y] = x+y :=
  Nat.mod_eq_of_lt h

theorem add64_eq {x y : Nat} (h : x+y < 2^64) : AluOp.apply (.add 64) [x,y] = x+y :=
  Nat.mod_eq_of_lt h

theorem shr32_eq {x : Nat} (h : x < 2^32) :
    AluOp.apply (.shr 32 false) [x,5] = x / 32 := by
  change (x % 2^32) >>> 5 = _
  rw [Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow]

theorem shift_eq {w x k : Nat} (hk : k < 2^32) (hkw : k ≤ w) (h : x * 2^k < 2^w) :
    AluOp.apply (.shl w) [x,k] = x * 2^k := by
  change (x <<< Nat.min (k % 2^32) w) % 2^w = x * 2^k
  have hmin : Nat.min k w = k := Nat.min_eq_left hkw
  rw [Nat.mod_eq_of_lt hk,hmin,Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]

theorem wide_eq {sg : Bool} {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) (hm : x*y < 2^64) :
    AluOp.apply (.mulWide 32 sg) [x,y] = x*y := by
  change ofInt 64 (product 32 sg x y) = x*y
  cases sg with
  | true => simp only [product,ite_true,toInt_small hx,toInt_small hy,← Int.natCast_mul,
      ofInt_natCast,Nat.mod_eq_of_lt hm]
  | false => simp only [product,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show x < 2^32 by omega),
      Nat.mod_eq_of_lt (show y < 2^32 by omega),ofInt_natCast,Nat.mod_eq_of_lt hm]

theorem disp_eval {ρ : Valuation} {t : Term} {n j : Nat} (ht : t.eval ρ = n) (hj : n+j < 2^64) :
    (.disp t 64 (j : Int) : Term).eval ρ = n+j := by
  simp only [Term.eval,ht,← Int.natCast_add,ofInt_natCast,Nat.mod_eq_of_lt hj]

theorem disp0_eval {ρ : Valuation} {t : Term} {n : Nat} (ht : t.eval ρ = n) (hj : n < 2^64) :
    (.disp t 64 0 : Term).eval ρ = n := by
  simpa only [Nat.cast_zero,Nat.add_zero] using disp_eval (j := 0) ht (by simpa only [Nat.add_zero])

theorem slotLoad_eq (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ)
    (hs : seqLens ℓ ≠ 0) (hm : slotMap ℓ ≠ 0) :
    slotLoad.eval (vals t) = slotMap ℓ + 4 * batch ℓ (row t) := by
  have hb := buffer_limit hc (KLaunch.Written.buffer ((hc.lengths hs _ (batch_lt hc hr)).1 hm).2.written)
  have hnum : batch ℓ (row t) < 2^31 := (Nat.div_le_self _ _).trans_lt (hr.trans (rows_lt hc))
  unfold slotLoad
  apply disp0_eval _ (by omega)
  change AluOp.apply (.add 64) [slotMap ℓ, AluOp.apply (.mulWide 32 true) [batch ℓ (row t),4]] = _
  rw [wide_eq hnum (by decide) (by omega)]
  rw [add64_eq (by omega)]
  omega

theorem lengthLoad_eq (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ) (hs : seqLens ℓ ≠ 0) :
    (lengthLoad (decide (slotMap ℓ ≠ 0))).eval (vals t) = seqLens ℓ + 4 * cacheSlot ℓ (batch ℓ (row t)) := by
  obtain ⟨_,_,hsmall,_,hw⟩ := hc.lengths hs _ (batch_lt hc hr)
  have hb := buffer_limit hc (KLaunch.Written.buffer hw.written)
  have hx : (if decide (slotMap ℓ ≠ 0) then cacheT else batchT).eval (vals t) =
      cacheSlot ℓ (batch ℓ (row t)) := by
    by_cases h : slotMap ℓ = 0 <;> simp [h,cacheT,batchT,Term.eval,vals,cacheSlot]
  unfold lengthLoad
  apply disp0_eval _ (by omega)
  change AluOp.apply (.add 64) [seqLens ℓ, AluOp.apply (.mulWide 32 true)
    [(if decide (slotMap ℓ ≠ 0) then cacheT else batchT).eval (vals t), 4]] = _
  rw [hx,wide_eq hsmall (by decide) (by omega)]
  rw [add64_eq (by omega)]
  omega

theorem tableLoad_eq (hc : Contract ℓ d sh) (t : Thread ℓ) (hr : row t < rows ℓ) :
    tableLoad.eval (vals t) = tableEntry ℓ (headRow ℓ (row t)) := by
  have hh := headRow_bound hc hr
  have hcap := buffer_limit hc hc.tableBuffer
  have hp : ptab ℓ + 16 * headRow ℓ (row t) < 2^64 := by omega
  unfold tableLoad
  apply disp0_eval _ (by simpa [tableEntry] using hp)
  change AluOp.apply (.add 64) [ptab ℓ,
    AluOp.apply (.mulWide 32 true) [
      AluOp.apply (.shl 32) [AluOp.apply (.madLo 32) [batch ℓ (row t),heads ℓ,kvHead ℓ (row t)],2],4]] = _
  have hidx : AluOp.apply (.madLo 32) [batch ℓ (row t), heads ℓ, kvHead ℓ (row t)] =
      headRow ℓ (row t) := by
    simp only [AluOp.apply,← headRow_eq hc]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hidx]
  rw [shift_eq (by decide : 2 < 2^32) (by decide) (by omega)]
  rw [wide_eq (by omega) (by decide) (by omega)]
  rw [add64_eq (by omega)]
  unfold tableEntry
  omega

def pieceOffset (site : Fin 5) : Nat := if site = 4 then 0 else site.val

theorem slot_eval (hc : Contract ℓ d sh) (t : Thread ℓ) {p : Nat} (site : Fin 5)
    (hs : splitRow ℓ (row t)) (hp : p + pieceOffset site < countFor t) :
    (selectedSlot site).eval (vals t p (site == 4) (pieceOffset site)) =
      pieceSlot ℓ (headRow ℓ (row t)) (p + pieceOffset site) := by
  have ⟨_,hw,hn⟩ := count_bounds hc hs
  have hw' := hc.warpRange.2
  have hfs := (hc.pieces _ hs).1
  let f := if p = 0 then firstParity ℓ (headRow ℓ (row t)) else 0
  have hf : f < 2 := by dsimp [f]; split <;> omega
  have hfirst (tail : Bool) (j : Nat) :
      firstPieceOffset.eval (vals t p tail j) = f := by
    have hp' : p < 2^32 := by omega
    change AluOp.apply .selp [firstParity ℓ (headRow ℓ (row t)),0,
      AluOp.apply (.setp .eq 32 false) [p,0]] = f
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hp',
      Nat.zero_mod,Int.natCast_zero,f]
    by_cases h : p = 0 <;> simp [h]
  have offset_sub (x k : Nat) (hk : k ≤ x) (hx : x < 2^32) (hkn : k ≤ 2^32) :
      AluOp.apply (.add 32) [x,2^32-k] = x-k := by
    change (x+(2^32-k)) % 2^32 = x-k
    rw [show x+(2^32-k) = x-k+2^32 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  fin_cases site
  · change AluOp.apply (.add 32)
      [AluOp.apply (.add 32) [firstPieceOffset.eval (vals t p false 0),slotBase t p false],4294967292] = _
    have hbase : slotBase t p false = 2*(warpFor t+p)+4 := rfl
    rw [hfirst,hbase]
    rw [add32_eq (x := f) (y := 2*(warpFor t+p)+4) (by omega)]
    rw [show (4294967292 : Nat) = 2^32-4 by norm_num,offset_sub _ 4 (by omega) (by omega) (by decide)]
    simp [pieceOffset,pieceSlot,warpFor,f]
    omega
  · change AluOp.apply (.add 32) [slotBase t p false, 4294967294] = _
    have hbase : slotBase t p false = 2*(warpFor t+p)+4 := rfl
    rw [hbase,show (4294967294 : Nat) = 2^32-2 by norm_num,offset_sub _ 2 (by omega) (by omega) (by decide)]
    simp [pieceOffset,pieceSlot,warpFor]
    omega
  · change slotBase t p false = _
    simp [pieceOffset,pieceSlot,slotBase,warpFor]
    omega
  · change AluOp.apply (.add 32) [slotBase t p false,2] = _
    rw [add32_eq (by simp [slotBase]; omega)]
    simp [pieceOffset,pieceSlot,slotBase,warpFor]
    omega
  · change AluOp.apply (.add 32)
      [firstPieceOffset.eval (vals t p true 0), slotBase t p true] = _
    rw [hfirst,add32_eq (by simp [slotBase]; omega)]
    simp [pieceOffset,pieceSlot,slotBase,warpFor,f]
    omega

theorem piece_addrs (hc : Contract ℓ d sh) (t : Thread ℓ) (p : Nat) (site : Fin 5)
    (hs : splitRow ℓ (row t)) (hp : p + pieceOffset site < countFor t) :
    let ρ := vals t p (site == 4) (pieceOffset site)
    (logLoad site).eval ρ = lseAddr ℓ (row t) (p + pieceOffset site) ∧
      (valueLoad site).eval ρ = opAddr ℓ (row t) (p + pieceOffset site) + 16 * lane t := by
  let ρ := vals t p (site == 4) (pieceOffset site)
  let j := p + pieceOffset site
  let k := pieceSlot ℓ (headRow ℓ (row t)) j
  let x := pieceRow ℓ (row t) j
  have hx : x < 2 * sh.warps * group ℓ := pieceRow_lt hc hs hp
  have hl := buffer_limit hc hc.lseBuffer
  have ho := buffer_limit hc hc.opBuffer
  have hlx := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hx)
  have hox := Nat.mul_le_mul_left 512 (Nat.succ_le_of_lt hx)
  have hg : group ℓ < 2^31 := (group_le hc).trans_lt (rows_lt hc)
  have hq := Nat.mod_lt (row t) (group_pos hc)
  have hk' : k < 2*sh.warps := slot_lt hc hs hp
  have hnr := hc.warpRange.2
  have hk : k < 2^31 := by omega
  have hq' : query ℓ (row t) < 2^31 := hq.trans hg
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  have hx' : k * group ℓ + query ℓ (row t) = x := rfl
  have hey : (slotRow site).eval ρ = x := by
    change AluOp.apply (.add 64) [
      AluOp.apply (.mulWide 32 true) [(selectedSlot site).eval ρ,group ℓ],
      AluOp.apply (.cvt 64 32 true) [query ℓ (row t)]] = x
    have hs' : (selectedSlot site).eval ρ = k := slot_eval hc t site hs hp
    rw [hs',wide_eq hk hg (by omega)]
    have hq64 : AluOp.apply (.cvt 64 32 true) [query ℓ (row t)] = query ℓ (row t) := by
      change ofInt 64 (toInt 32 (query ℓ (row t))) = _
      rw [toInt_small hq',ofInt_natCast,Nat.mod_eq_of_lt (by omega)]
    rw [hq64,add64_eq (by omega)]
    exact hx'
  have halane : opLane.eval ρ = op ℓ + 16 * lane t := by
    change AluOp.apply (.add 64) [op ℓ, AluOp.apply (.mulWide 32 false) [lane t,16]] = _
    rw [wide_eq (by omega) (by decide) (by omega)]
    rw [add64_eq (by omega)]
    omega
  change (logLoad site).eval ρ = lseAddr ℓ (row t) j ∧
    (valueLoad site).eval ρ = opAddr ℓ (row t) j + 16 * lane t
  constructor
  · unfold logLoad
    apply disp0_eval _ (by simp only [lseAddr,← show x = pieceRow ℓ (row t) j from rfl]; omega)
    change AluOp.apply (.add 64) [lse ℓ, AluOp.apply (.shl 64) [(slotRow site).eval ρ,2]] = _
    rw [hey,shift_eq (by decide) (by decide) (by omega)]
    rw [add64_eq (by omega)]
    change lse ℓ + x * 4 = lse ℓ + 4 * x
    omega
  · unfold valueLoad
    apply disp0_eval _ (by simp only [opAddr,← show x = pieceRow ℓ (row t) j from rfl]; omega)
    change AluOp.apply (.add 64) [opLane.eval ρ, AluOp.apply (.shl 64) [(slotRow site).eval ρ,9]] = _
    rw [hey,halane,shift_eq (by decide) (by decide) (by omega)]
    rw [add64_eq (by omega)]
    change op ℓ + 16 * lane t + x * 512 = op ℓ + 512 * x + 16 * lane t
    omega

theorem out_eval (hc : Contract ℓ d sh) (t : Thread ℓ) {p j : Nat} {tail : Bool}
    (hr : row t < rows ℓ) (off : Nat) (hoff : off ≤ 4) :
    (.disp outTerm 64 (off : Int) : Term).eval (vals t p tail j) = output ℓ + 8 * linear t + off := by
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  have hb := buffer_limit hc hc.outputBuffer
  have he := row_lane t
  have hr' := rows_lt hc
  have ha : output ℓ + 8 * linear t + off < 2^64 := by omega
  apply disp_eval _ ha
  simp only [outTerm,add64,wide,shift,arg,rowT,laneT,Term.eval,vals]
  change AluOp.apply (.add 64) [
    AluOp.apply (.add 64) [output ℓ, AluOp.apply (.mulWide 32 false) [row t,256]],
    AluOp.apply (.mulWide 32 false) [AluOp.apply (.shl 32) [lane t,1],4]] = _
  rw [wide_eq (x := row t) (by omega) (by decide) (by omega)]
  rw [add64_eq (x := output ℓ) (by omega)]
  rw [shift_eq (by decide) (by decide) (by omega)]
  rw [wide_eq (by omega) (by decide) (by omega)]
  rw [add64_eq (by omega)]
  omega

end Lachesis.SealKV
