import Proofs.FA4.Staging.Vector
import Proofs.FA4.Matrix.Inspect
import Proofs.Kit.Matrix.Port

/-! # The actual tensor-map copies and vector stores in a checked slice -/

namespace Lachesis.FA4.Staging

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s : Slice} {pc base : Nat} {w : Bool}
  {v : State} {c : Call} {op : Op} {a : Source} {g u : Nat}

theorem load_args {f : Cut.Frame} (hm : (Op.load a u).matches f c) :
    ∃ y z w, c = ⟨.loadBox,[.lit (1024+(a.base 1 0 f.u+16384*u)),
      .lit (paramGeneric+(a.idx+1)*262144),.lit (1024+a.full 1 0 f.u),.lit (64*u),y,z,w]⟩ := by
  simp only [Op.matches] at hm
  split at hm <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at hm
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := hm
  exact ⟨_,_,_,rfl⟩

theorem Source.positions (ht : t.2.val/32 = 14) (a : Source) (s : Slice) :
    let f := s.frame (passes ℓ t.1) (keys ℓ) t.2 w
    a.base 1 0 f.u = a.base (keys ℓ) (s.o-1) s.j ∧ a.full 1 0 f.u = a.full (keys ℓ) (s.o-1) s.j := by
  have hper : Cut.period t.2 = 6 := by unfold Cut.period; split_ifs <;> omega
  cases a <;> simp [Source.base,Source.full,Site.ring,Matrix.kvBase,Slice.frame,hper]; omega

theorem Source.bounds {k j : Nat} (ha : a.valid k j) (i : Nat) (hu : u < 2) :
    let sh := a.base k i j + 16384*u
    let b := a.full k i j
    a.idx ∈ [5,6,7] ∧ 240 ≤ sh ∧ sh % 128 = 0 ∧ sh+16384 ≤ 232448 ∧ b % 8 = 0 ∧ b < 240 := by
  rcases a with ⟨_⟩ | ⟨_|_⟩ <;>
    simp [Source.valid,Source.idx,Source.base,Source.full,Site.ring,Matrix.kvBase,Matrix.qBase] at ha ⊢ <;>
    omega

theorem Op.ordinary {f : Cut.Frame} (hm : op.matches f c) : c.tag ≠ .shuffle ∧ c.tag ≠ .dealloc := by
  cases op
  · obtain ⟨_,_,_,rfl⟩ := load_args hm
    simp
  all_goals
    simp only [Op.matches,decide_eq_true_eq] at hm
    subst c
    simp

section

variable (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hf : v.fault = false)
  (hs : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))

include hd hc hf hs

private theorem load_step (ho : Occurs ℓ t w (s.pos pc) (.load a u))
    (hm : (Op.load a u).matches (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) c) :
    Yields ((ℓ.prog d).env t) v (fun r => (Op.load a u).record ℓ d t.1 t.2 (s.o-1) s.j r) := by
  obtain ⟨_,_,⟨ht,_,ha,hu⟩,_⟩ := ho
  obtain ⟨hi,_,hal,hb,h8,h240⟩ := Source.bounds ha (s.o-1) hu
  obtain ⟨y,z,x,rfl⟩ := load_args hm
  apply Seen.yields hf hs
  intro i ds hc'
  have h := hc'.matrix
  obtain ⟨hbase,hfull⟩ := Source.positions (w := w) ht a s
  simp only [Call.eval,List.map_cons,List.map_nil,Term.eval,mapM_head,hbase,hfull] at h
  obtain ⟨dst,src,mb,cs,rfl,h₀,h₁,h₂,h₃⟩ := h
  have hcs := mapM_post h₃ (toInt 32)
  have hu' : toInt 32 (64*u) = 64*(u : Int) := by interval_cases u <;> decide
  simp only [List.map_cons,List.map_nil,hu'] at hcs
  have hx := load_box (s := v) (c := t.1) (t := t.2) (idx := a.idx) hd hc hi hal hb h8 h240 h₀ h₁ h₂ hcs
  refine ⟨hx.1,?_⟩
  rintro r v' ⟨vs,he⟩ _
  exact (hx.2 vs r v' he).2

private theorem store_step (ho : Occurs ℓ t w (s.pos pc) (.store g u))
    (hm : (Op.store g u).matches (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) c) :
    Yields ((ℓ.prog d).env t) v (fun r => (Op.store g u).record ℓ d t.1 t.2 (s.o-1) s.j r) := by
  obtain ⟨ho,hp,⟨_,_,_,hg,hu⟩,_⟩ := ho
  have hi : s.o - 1 < passes ℓ t.1 := by simp only [Slice.pos] at ho hp; omega
  simp only [Op.matches,decide_eq_true_eq] at hm
  subst c
  apply Seen.yields hf hs
  intro i ds hc'
  have h := hc'.matrix
  simp only [Call.eval,List.map_cons,Term.eval,mapM_head] at h
  obtain ⟨dst,src,cs,rfl,h₁,h₀,h₂⟩ := h
  have hcs := mapM_post h₂ (toInt 32)
  unfold Slice.word at hcs
  rw [(Cut.rows hc hi hg (by decide : 0 < 128) base s.j).1 _ hu] at hcs
  have ha : (oBase g+16384*u)%128 = 0 := by unfold oBase; omega
  have hb : oBase g+16384*u+16384 ≤ 232448 := by unfold oBase; omega
  have hx := store_box (s := v) (c := t.1) (t := t.2) hd hc (hc.work_lt.mpr hi) hg hu ha hb h₀ h₁ hcs
  refine ⟨hx.1,?_⟩
  rintro r v' ⟨vs,he⟩ _
  exact (hx.2 vs r v' he).2

theorem Op.record_step (ho : Occurs ℓ t w (s.pos pc) op)
    (hm : op.matches (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) c) :
    Yields ((ℓ.prog d).env t) v (fun r => op.record ℓ d t.1 t.2 (s.o-1) s.j r) := by
  cases op
  · exact load_step hd hc hf hs ho hm
  · exact store_step hd hc hf hs ho hm
  all_goals
    simp only [Op.matches,decide_eq_true_eq] at hm
    subst c
    apply Seen.yields hf hs
    intro i ds hc'
    have h := hc'.matrix
    simp only [Call.eval,List.map_cons,List.map_nil,Term.eval,mapM_head] at h
  · obtain ⟨_,_,⟨_,_,hg,hj⟩,_⟩ := ho
    obtain ⟨a,xs,rfl,hn,⟨ha,_⟩,hx⟩ := h
    obtain ⟨r,he,hr⟩ := vector_step (s := v) (c := t.1) (t := t.2) hd hc hg hj ha hn hx
    refine ⟨⟨(),r,_,he⟩,?_⟩
    rintro r' v' ⟨⟨⟩,he'⟩ _
    cases he.symm.trans he'
    exact hr
  all_goals
    subst i
    refine ⟨⟨(),_,_,rfl⟩,?_⟩
    rintro r v' ⟨⟨⟩,he⟩ _
    exact (Prod.mk.inj (Option.some.inj he.symm)).1

end

end Lachesis.FA4.Staging
