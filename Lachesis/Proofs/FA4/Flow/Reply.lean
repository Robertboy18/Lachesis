import Proofs.Kit.Flow.Return
import Proofs.FA4.Warp.Elect
import Proofs.FA4.Profile

/-!
# Returned registers of FA4 instructions

Only parameter loads, the shared allocation address, shuffles and elections return values the checker needs. The ballot is deliberately unknown. The two branches that read ballot results are checked in both directions.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def paramTerm (addr j k : Nat) : Term :=
  .var (1024 + Nat.pair addr (Nat.pair j k))

def paramWord (ℓ : KLaunch) (addr j k : Nat) : Nat :=
  arg ℓ (addr / 262144 - 1) (addr % 262144 + j*k) k

/-- The low indices name the scalar inputs of a cut. -/
def valuation (ℓ : KLaunch) (v : Nat → Nat) : Valuation :=
  fun n => if n < 1024 then v n else
    let (addr,z) := Nat.unpair (n-1024)
    let (j,k) := Nat.unpair z
    paramWord ℓ addr j k

@[simp] theorem eval_param (ℓ : KLaunch) (v : Nat → Nat) (addr j k : Nat) :
    (paramTerm addr j k).eval (valuation ℓ v) = paramWord ℓ addr j k := by
  simp [paramTerm, Term.eval, valuation]

def baseAddress : Term := .var 0

def reply (entry win : Bool) (reduce : Term → Term) (pc : Nat) (c : Call) : Option (List Value) :=
  match c.tag with
  | .load (.sp .param) k n => match c.args with
    | [.lit addr] => some ((List.range n).map fun j => some (paramTerm addr j k))
    | _ => none
  | .load (.sp .shared) _ n =>
    some (if entry && pc == 559 then [some baseAddress] else List.replicate n none)
  | .load .. => none
  | .shuffle => match c.args with
    | [x] => some [part reduce (some x) 0 32, some (.lit 1)]
    | _ => none
  | .elect => some [none, some (.lit win.toNat)]
  | .ballot | .arrive | .parity => some [none]
  | .tcLd n => some (List.replicate n none)
  | _ => some []

def config (entry win : Bool) (reduce : Term → Term) (a b : Bool) : Config :=
  { reduce
    reply := fun pc _ => reply entry win reduce pc
    choose := fun pc => if pc = 3567 then some a else if pc = 3792 then some b else none }

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {wins : Thread ℓ → Bool} {ρ : Valuation} {entry : Bool} {reduce : Term → Term}
  {v : Nat → Nat}

abbrev ThreadTape (d : KDecoded) {ℓ : KLaunch} (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) :=
  Tape ((ℓ.prog d).env t) (runs t)

/-- A definite word chosen from the run. Its value is used only if the record loading it has been reached. -/
noncomputable def loadedBase (x : ThreadTape d runs t) : Nat :=
  ((x.st (x.visit 0 559 + 1)).regs 458).getD 0

theorem address_line (hd : decodeKernelText text = .ok d) :
    d.body[559]? = some (none, .ld .weak (.sp .shared) 4 [458] (.disp 23 32 280)) := by
  have h : (decodeKernelText text).toOption.bind (fun d => d.body[559]?) =
      some (none, .ld .weak (.sp .shared) 4 [458] (.disp 23 32 280)) := by native_decide
  rw [hd] at h
  exact h

theorem params_fit {a k n : Nat} {cs : List (Val × Nat)} (v : Nat → Nat)
    (hl : cs.length = n) (hg : ∀ j z, cs[j]? = some z → z.2 = paramWord ℓ a j k) :
    List.Forall₂ (Fits (valuation ℓ v)) ((List.range n).map fun j => some (paramTerm a j k)) (cs.map Prod.snd) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl],?_⟩
  intro i hi hi'
  have he := hg i _ (List.getElem?_eq_getElem (by simpa using hi' : i < cs.length))
  simpa [List.get_eq_getElem] using he.symm

structure Inputs (ℓ : KLaunch) (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc))
    (wins : Thread ℓ → Bool) : Prop where
  decode : decodeKernelText text = .ok d
  contract : Contract ℓ d
  run : (ℓ.prog d).Runs runs
  read : Warp.Inputs ℓ d runs
  elect : Warp.Elections ℓ d runs wins

section Step

variable (H : Inputs ℓ d runs wins) (x : ThreadTape d runs t)
  {j base : Nat} {s s' : State} {i : Instr Nat} {p : Port} {ts : List Term} {vs : List Value}

include H in
private theorem param_reply {addr k : Nat} {cs : List (Val × Nat)} {ds : List Reg} {r : StepOut Loc}
    {g : Guard Reg}
    (hi : (runs t)[j]? = some r) (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((runs t).take j) s)
    (hv : Valid ((ℓ.prog d).env t) s r s')
    (hc : d.body[s.pc]? = some (g, .ld .weak (.sp .param) k ds (.imm addr)))
    (hq : Instr.step ((ℓ.prog d).env t) s (.ld .weak (.sp .param) k ds (.imm addr)) cs = some (r,s')) :
    Results (valuation ℓ v) s s' ds ((List.range ds.length).map fun j => some (paramTerm addr j k)) := by
  obtain ⟨hl,hg⟩ := param_load_values H.decode H.contract (H.read hi hv hs) hc hq
  exact fun _ hb => (hb.write ds (params_fit v hl hg)).change (Writes.vector hq).2

include H in
private theorem load_reply {k : Nat} {cs : List (Val × Nat)} {ds : List Reg} {r : StepOut Loc}
    {g : Guard Reg} {a : Src Reg}
    (hb : entry → base = 0 ∧ v 0 = loadedBase x) (hf : x.First base j)
    (hc : d.body[(x.st j).pc]? = some (g, .ld .weak (.sp .shared) k ds a))
    (hq : Instr.step ((ℓ.prog d).env t) (x.st j) (.ld .weak (.sp .shared) k ds a) cs = some (r,x.st (j+1))) :
    Results (valuation ℓ v) (x.st j) (x.st (j+1)) ds
      (if entry && (x.st j).pc == 559 then [some baseAddress] else List.replicate ds.length none) := by
  obtain ⟨hl,hr⟩ := Writes.vector hq
  split
  · rename_i he
    obtain ⟨hen,hpc⟩ := Bool.and_eq_true_iff.mp he
    replace hpc := beq_iff_eq.mp hpc
    obtain ⟨rfl,hb0⟩ := hb hen
    have hh := address_line H.decode
    rw [hpc,hh] at hc
    obtain ⟨-,_,rfl,rfl,rfl⟩ := by simpa using hc
    obtain _ | ⟨y, _ | tail⟩ := cs <;> try simp at hl
    apply Results.one hr
    rw [fits_term, baseAddress, Term.eval]
    change v 0 = _
    have he := x.visit_eq hf
    rw [hpc] at he
    rw [hb0, loadedBase, he, hr]
    simp [TState.set]
  · exact Results.any hl hr

include H in
private theorem shuffle_reply {dst pred : Nat} {a m : Src Reg} {mt : Meet}
    {g : Guard Reg} {r : StepOut Loc}
    (hs : Sound (valuation ℓ v) reduce) (hi : (runs t)[j]? = some r)
    (hc : d.body[s.pc]? = some (g, .shfl .idx dst pred a (.imm 0) (.imm 31) m))
    (hq : Instr.step ((ℓ.prog d).env t) s (.shfl .idx dst pred a (.imm 0) (.imm 31) m) mt = some (r,s'))
    (hf : s'.fault = false)
    (hh : [a].mapM (s.val ((ℓ.prog d).env t)) = some (ts.map (Term.eval (valuation ℓ v))))
    (hv : reply entry (wins t) reduce s.pc ⟨.shuffle,ts⟩ = some vs) :
    Results (valuation ℓ v) s s' [dst,pred] vs := by
  obtain ⟨n,hn,he⟩ := shfl_values H.decode H.contract H.run H.read hi hc hq hf
  rcases ts with _|⟨x,_|xs⟩ <;> try contradiction
  cases hv
  have hx : x.eval (valuation ℓ v) = n := by simpa [hn] using hh.symm
  exact Results.two he (by simpa [bits] using (part_fits hs (fits_term.mpr hx) 0 32)) (fits_term.mpr rfl)

include H in
set_option maxHeartbeats 1600000 in
private theorem returned (hs : Sound (valuation ℓ v) reduce)
    (hb : entry → base = 0 ∧ v 0 = loadedBase x) (hfirst : x.First base j)
    (hf : x.Live (j+1)) {r : StepOut Loc} (hi : (runs t)[j]? = some r)
    {g : Guard Nat} (hcode : d.body[(x.st j).pc]? = some (g,i))
    (hstep : Took ((ℓ.prog d).env t) (x.st j) i r (x.st (j+1)))
    (hkeep : ∀ u, u ∉ p.outputs → (x.st (j+1)).regs u = (x.st j).regs u)
    (hp : port i = some p)
    (hx : p.inputs.mapM ((x.st j).val ((ℓ.prog d).env t)) = some (ts.map (Term.eval (valuation ℓ v))))
    (hv : reply entry (wins t) reduce (x.st j).pc ⟨p.tag,ts⟩ = some vs) :
    Results (valuation ℓ v) (x.st j) (x.st (j+1)) p.outputs vs := by
  have keep : p.outputs = [] → Results (valuation ℓ v) (x.st j) (x.st (j+1)) [] [] := fun he =>
    Results.keep (funext fun u => hkeep u (by rw [he]; simp))
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals try contradiction
  all_goals replace hp := Option.some.inj hp
  all_goals subst p
  all_goals try (exact (show ∀ z, some ([] : List Value) = some z →
    Results (valuation ℓ v) (x.st j) (x.st (j+1)) [] z from fun z hz => (Option.some.inj hz) ▸ keep rfl) vs hv)
  all_goals obtain ⟨ch,hstep⟩ := hstep
  · rename_i sp k ds a
    cases sp <;> try contradiction
    rename_i sp
    cases sp <;> try contradiction
    case shared =>
      cases hv
      exact load_reply H x hb hfirst hcode hstep
    case param =>
      obtain ⟨addr,rfl⟩ := Warp.slots_immediate (warp_facts H.decode).2.2.2.1 hcode
      simp only [reply] at hv
      split at hv
      · rename_i addr'
        have he : addr = addr' := by simpa [TState.val, Term.eval] using hx
        subst addr'
        cases hv
        exact param_reply H hi (x.prior (Nat.le_of_succ_le hf.1)) (x.step hi) hcode hstep
      · contradiction
  · exact shuffle_reply H hs hi hcode hstep hf.2 hx hv
  · cases hv
    obtain ⟨z,_,_,_,hz⟩ := H.elect hi hcode hstep hf.2
    exact Results.two hz (fits_unknown _ z) (fits_term.mpr (by cases he : wins t <;> rfl))
  · cases hv
    exact Writes.vote hstep hf.2
  · cases hv
    rcases ch with ⟨v,n⟩
    exact Writes.arrive hstep
  · cases hv
    rcases ch with ⟨v,w⟩
    exact Writes.parity hstep
  · cases hv
    rcases ch with ⟨mt,cs⟩
    exact Writes.tc hstep hf.2

include H in
theorem Inputs.replies (hs : Sound (valuation ℓ v) reduce)
    (hb : entry → base = 0 ∧ v 0 = loadedBase x) (a b : Bool) (log : Log) :
    x.Replies base (config entry (wins t) reduce a b) (valuation ℓ v) log := by
  rintro j i ⟨tag,ts⟩ ds vs _ _ hfirst ⟨g,hcode,hg⟩ ⟨args,data,hp,hx,_⟩ hreply hf
  let p : Port := ⟨tag,args,data,ds⟩
  have hi : j < (runs t).length := hf.1
  have hri := List.getElem?_eq_getElem hi
  have hstep := took hcode hg (x.fault_free hi) (x.step hri)
  obtain ⟨hw,hnext⟩ := port_footprint (p := p) hp hg
  obtain ⟨c, h⟩ := hstep
  have hfacts := Warp.instr_facts hg h
  refine ⟨Option.some.inj ((hfacts.pc hf.2).symm.trans hnext),?_⟩
  apply returned H x (p := p) (ts := ts) hs hb hfirst hf hri hcode ⟨c,h⟩ _ hp hx hreply
  exact fun u hu => hfacts.regs hf.2 u (by rwa [hw])

end Step

end Lachesis.FA4
