import Proofs.FA4.Warp.Facts
import Proofs.FA4.Point
import Proofs.Kit.Flow.Return

/-! # Parameter loads, tensor map prefetches and exits -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def Parameter (d : KDecoded) (r : StepOut Loc) : Prop :=
  r.unit = [] ∧ ∀ stage ∈ r.own, ∀ e ∈ stage, e = .exit ∨
    ∃ ls x, e = .acc ⟨ls,.read .weak .ret x⟩ ∧ ∀ l ∈ ls, ∃ v ∈ d.params, ∃ b, l = .byte v.name none b

def Simple (z : Effect) : Prop :=
  (∃ k n, z.tag = .load (.sp .param) k n) ∨ z.tag = .exit ∨
    (z.tag = .prefetchMap ∧ ∃ i ∈ [5,6,7,8], z.args = [paramGeneric + (i+1)*262144])

private theorem parameter_load {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v : State}
    {g : Guard Reg} {k x : Nat} {ds : List Reg}
    (hd : decodeKernelText text = .ok d)
    (hcode : d.body[v.pc]? = some (g, .ld .weak (.sp .param) k ds (.imm x))) :
    let e := (ℓ.prog d).env t
    let i : Instr Reg := .ld .weak (.sp .param) k ds (.imm x)
    Can e v i ∧ ∀ r v', Took e v i r v' → Parameter d r := by
  dsimp only
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (param_footprint (t := t) hd hcode)
  have ha : v.val ((ℓ.prog d).env t) (.imm x) = some x := rfl
  let zeros : List (Val × Nat) := List.replicate ds.length (.num 0, 0)
  have hguard : (guard (zeros.length = ds.length ∧ ∀ c ∈ zeros, Loaded k c.1 c.2) : Option Unit) = some () := by
    refine (Option.guard_eq_some' _).mpr ⟨List.length_replicate, ?_⟩
    intro c hc
    rw [(List.mem_replicate.mp hc).2]
    simp [Loaded]
  have hsome : (Instr.step ((ℓ.prog d).env t) v (.ld .weak (.sp .param) k ds (.imm x)) zeros).isSome := by
    simp [Instr.step, loadStep, ha, hls, hguard, Option.pure_def]
  obtain ⟨⟨r₀, v₀⟩, hchosen⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨⟨zeros, r₀, v₀, hchosen⟩, ?_⟩
  rintro r v' ⟨cs, hstep⟩
  simp only [Instr.step, loadStep, ha, hls, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hstep
  obtain ⟨_, _, rfl, _⟩ := hstep
  refine ⟨rfl, ?_⟩
  intro stage hstage event hevent
  rw [List.mem_singleton] at hstage
  subst stage
  obtain ⟨⟨fp, w, _⟩, hzip, rfl⟩ := List.mem_map.mp hevent
  refine .inr ⟨fp, w, rfl, ?_⟩
  intro l hl
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
  obtain ⟨_, _, hls⟩ := hls
  obtain ⟨_, _, hfp⟩ := mapM_mem hls fp (List.of_mem_zip hzip).1
  obtain ⟨_, _, hloc⟩ := mapM_mem hfp l hl
  rw [Warp.env_locate_param] at hloc
  exact Warp.paramLoc_byte hloc

theorem simple_steps {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v : State} {z : Effect}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hf : v.fault = false)
    (h : Seen ((ℓ.prog d).env t) v (some z)) (hs : Simple z) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧
    ∀ r v', Valid ((ℓ.prog d).env t) v r v' → Parameter d r := by
  obtain ⟨i, ds, ⟨g, hcode, hg⟩, args, data, hp, ha, _⟩ := h
  suffices Can ((ℓ.prog d).env t) v i ∧
      ∀ r v', Took ((ℓ.prog d).env t) v i r v' → Parameter d r from
    ⟨this.1.valid hcode hg hf, fun r v' hr => this.2 r v' (took hcode hg hf hr)⟩
  unfold Simple at hs
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals simp only [Option.some.injEq, Port.mk.injEq, reduceCtorEq] at hp
  all_goals rw [← hp.1] at hs
  all_goals simp only [reduceCtorEq, exists_false, false_or, or_false, false_and, true_and, or_true] at hs
  · obtain ⟨_, _, htag⟩ := hs
    obtain ⟨rfl, _, _⟩ := Tag.load.inj htag
    obtain ⟨_, rfl⟩ := Warp.slots_immediate (warp_facts hd).2.2.2.1 hcode
    exact parameter_load (t := t) hd hcode
  · rename_i src
    obtain ⟨j, hj, hz⟩ := hs
    rw [← hp.2.1, hz] at ha
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq, and_true] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨m, hm, _⟩ := hc.maps j hj
    have hlookup : ((ℓ.prog d).env t).tmap (paramGeneric + (j+1)*262144) = some m := by
      change ℓ.maps.lookup (paramGeneric + (j+1)*262144) = some m
      rw [mapAt_eq hd] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact hm
    have hstep : Instr.step ((ℓ.prog d).env t) v (.prefetchMap src) () = some (⟨[], []⟩, v.adv) := by
      simp [Instr.step, hx, hlookup, Option.pure_def]
    refine ⟨⟨(), _, _, hstep⟩, ?_⟩
    rintro r v' ⟨⟨⟩, hr⟩
    rw [hstep] at hr
    cases hr
    simp [Parameter]
  · refine ⟨⟨(), _, _, rfl⟩, ?_⟩
    rintro r v' ⟨⟨⟩, hstep⟩
    cases hstep
    simp [Parameter]

end Lachesis.FA4
