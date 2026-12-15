import Proofs.FA4.Staging.Issue

/-! # The phase projection sees one signal per tensor load -/

namespace Lachesis.FA4.Staging

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s : Slice} {pc : Nat} {w : Bool}
  {c : Call} {op : Op} {r : StepOut Loc} {ρ : Valuation}
  {m i g u n sh b : Nat}

private theorem load_protocol (hs : 240 ≤ sh) (hr : LoadBox ℓ d m i sh b r) :
    FA4.Records m (some (.load b)) r := by
  obtain ⟨src,dst,fill,v,q,rfl,hperm,hsrc⟩ := hr
  have off : ∀ l ∈ dst ++ fill, OffWord l := by
    intro l hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hl)
    exact hs.trans (Nat.le_add_right _ _)
  let rest : List (Access Loc Nat .unit) := if fill.isEmpty then [] else [⟨fill,.write .weak 0⟩]
  refine ⟨⟨src,.read .weak (.feed .src) v⟩,⟨dst,.copy 0⟩,q,rest,rfl,⟨?_,trivial⟩,
    ⟨fun l hl => off l (List.mem_append_left _ hl),trivial⟩,?_⟩
  · intro l hl
    obtain ⟨_,_,_,_,he⟩ := hsrc l hl
    obtain ⟨_,_,rfl⟩ := allocLoc_heap he
    trivial
  · intro x hx
    unfold rest at hx
    split at hx
    · contradiction
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨fun l hl => off l (List.mem_append_right _ hl),trivial⟩

private theorem store_protocol (hr : StoreBox ℓ d m (oBase g+16384*u) i g u r) :
    FA4.Records m none r := by
  obtain ⟨src,dst,v,rfl,hsrc,hdst⟩ := hr
  constructor
  · simp [OtherEv]
  intro xs hxs x hx
  obtain rfl := List.mem_singleton.mp hxs
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨?_,trivial⟩
    intro l hl
    obtain ⟨j,_,rfl⟩ := hsrc l hl
    change 240 ≤ oBase g + 16384*u + j
    unfold oBase
    omega
  obtain rfl := List.mem_singleton.mp hx
  refine ⟨?_,trivial⟩
  intro l hl
  obtain ⟨_,_,he⟩ := hdst l hl
  obtain ⟨_,_,rfl⟩ := allocLoc_heap he
  trivial

private theorem vector_protocol (hs : 240 ≤ sh) (hr : Vector m sh r) :
    FA4.Records m none r := by
  obtain ⟨hu,es,ho,hn,hk⟩ := hr
  refine ⟨?_,by simp [hu]⟩
  intro xs hxs x hx
  rw [ho] at hxs
  obtain rfl := List.mem_singleton.mp hxs
  obtain ⟨k,he⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨v,hv⟩ := hk k (hn ▸ (List.getElem?_eq_some_iff.mp he).1)
  obtain rfl := Option.some.inj (he.symm.trans hv)
  refine ⟨?_,trivial⟩
  intro l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  change 240 ≤ sh+k*4+j
  omega

theorem Op.protocol (ho : Occurs ℓ t w (s.pos pc) op)
    (hm : op.matches (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) c)
    (hr : op.record ℓ d t.1 t.2 (s.o-1) s.j r) :
    FA4.Records t.1 (Matrix.signal (c.eval ρ)) r := by
  cases op
  case load a u =>
    obtain ⟨ht,_,ha,hu⟩ := ho.2.2.1
    obtain ⟨_,_,_,rfl⟩ := load_args hm
    simp only [Call.eval,Matrix.signal,List.map_cons,Term.eval,Nat.add_sub_cancel_left,
      (a.positions (w := w) ht s).2]
    exact load_protocol (a.bounds ha (s.o-1) hu).2.1 hr
  all_goals
    simp only [Op.matches,decide_eq_true_eq] at hm
    subst c
  · exact store_protocol hr
  · apply vector_protocol _ hr
    unfold vectorBase oBase
    omega
  all_goals
    simp only [Op.record] at hr
    subst r
    simp [Call.eval,Matrix.signal,FA4.Records,OtherEv]

end Lachesis.FA4.Staging
