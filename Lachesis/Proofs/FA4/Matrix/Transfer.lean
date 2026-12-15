import Proofs.Kit.Matrix.Port
import Proofs.FA4.Matrix.Inspect

/-! # From ports to the lane transfers and their synchronization records -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {p : Point} {w : Bool}
  {v v' : State} {r : StepOut Loc} {ρ : Valuation}

theorem lane_step (ht : transferAt ℓ t p) (hf : v.fault = false)
    (hs : Seen ((ℓ.prog d).env t) v (some ((laneCall t.2 p.pc).eval ρ))) :
    Yields ((ℓ.prog d).env t) v (Records ℓ t w p) := by
  apply Seen.yields hf hs
  intro i ds hm
  have h := hm.matrix
  cases hw : laneStore p.pc with
  | false =>
    simp only [laneCall,hw,Bool.false_eq_true,↓reduceIte,Call.eval,List.map_cons,
      List.map_nil,Term.eval,mapM_head] at h
    obtain ⟨a,rfl,hn,hb,_⟩ := h
    change v.val (ℓ.env d t.1 t.2) a = some (laneAddr t.2 p.pc) at hb
    refine ⟨tc_load_some hb ht.2.mod_addr (ht.2.size hn) 0,?_⟩
    rintro r v' ⟨⟨mt,vs⟩,hs⟩ hf'
    exact Records.load ht hb hf' hn hw hs
  | true =>
    simp only [laneCall,hw,↓reduceIte,Call.eval,List.map_cons,List.map_nil,Term.eval,mapM_head] at h
    obtain ⟨a,xs,rfl,hn,⟨hb,_⟩,hx⟩ := h
    obtain ⟨vs,hx⟩ := Option.isSome_iff_exists.mp hx
    change v.val (ℓ.env d t.1 t.2) a = some (laneAddr t.2 p.pc) at hb
    refine ⟨tc_store_some hb ht.2.mod_addr (ht.2.size hn) hx 0,?_⟩
    rintro r v' ⟨mt,hs⟩ hf'
    exact Records.store ht hb hf' hx hn hw hs

theorem Marker.record_step {m : Marker} (hp : v.pc = p.pc) (hf : v.fault = false)
    (hs : Seen ((ℓ.prog d).env t) v (some (m.call.eval ρ)))
    (hv : Valid ((ℓ.prog d).env t) v r v') (hf' : v'.fault = false) :
    m.record ℓ d t p r := by
  obtain ⟨i,ds,⟨g,hg,hon⟩,hm⟩ := hs
  have h := hm.matrix
  have ht := took hg hon hf hv
  cases m <;> simp only [Marker.call,Call.eval] at h <;> subst i <;> obtain ⟨ch,he⟩ := ht
  · exact (Prod.mk.inj (Option.some.inj he.symm)).1
  · exact (Prod.mk.inj (Option.some.inj he.symm)).1
  · exact ⟨v,ch,(tc_wait_step he hf').1⟩
  · rw [Instr.step] at he
    rcases meetStep_cases he with ⟨_,hr,_⟩ | ⟨_,_,rfl⟩
    · exact ⟨v,ch,hp,by rw [List.append_nil] at hr; exact hr⟩
    contradiction

end Lachesis.FA4.Matrix
