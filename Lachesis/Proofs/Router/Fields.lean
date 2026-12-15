import Proofs.Router.Contract
import Proofs.Kit.Warp.Sites

/-!
# The scalar and vector parameter loads

Each lane reads fields of the 224-byte by-value argument. The parameter
lookup used in the meeting proof gives the same number at each load
as slicing that argument, including both words of a vector load.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}

private theorem field_value (hd : Decoded d) (hc : Launch ℓ d) (o k : Nat) :
    bytesNum (((List.range k).map fun b => Loc.byte parameter.name none (o+b)).map (ℓ.init d)) =
      (ℓ.arg 0).field o k := by
  have h := hd.2.2.2.2.1.1
  have ha := KLaunch.init_arg hc.admits (by simp [h]) (show d.params[0]? = some parameter by rw [h]; rfl)
  let xs := ((List.range k).map fun b => Loc.byte parameter.name none (o+b)).map (ℓ.init d)
  have len : xs.length = k := by simp [xs]
  have low : ∀ v ∈ xs, ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨_,hl,rfl⟩ := List.mem_map.1 hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hl
    exact ⟨_,Nat.mod_lt _ (by decide),ha _⟩
  change bytesNum xs = ℓ.arg 0 / 256^o % 256^k
  rw [← Nat.mod_eq_of_lt (len ▸ bytesNum_lt low : bytesNum xs < 256^k)]
  apply mod_of_bytes
  intro i hi
  have he := bytesNum_byte low i _ (List.getElem?_eq_getElem (show i < xs.length by omega))
  simp only [xs,List.getElem_map,List.getElem_range,ha] at he
  rw [Nat.div_div_eq_div_mul,← pow_add]
  exact (Val.num.inj he).symm

theorem field_elems (hd : Decoded d) (hc : Launch ℓ d) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    {off k m : Nat} (hk : 0 < k) (hm : 0 < m) (ha : 8 % (k*m) = 0) (ho : off % (k*m) = 0)
    (hb : off + k*m ≤ 224) :
    ∃ fps, ((ℓ.prog d).env t).elems (.sp .param) k m (262144+off) = some fps ∧
      fps.length = m ∧ (∀ fp ∈ fps, fp ≠ [] ∧ ∀ l ∈ fp, ∃ b < 224, l = .byte parameter.name none b) ∧
      (∀ j < m, Warp.paramVal d ℓ k (262144+off) j = (ℓ.arg 0).field (off+j*k) k) := by
  have h := hd.2.2.2.2.1
  have here {o a : Nat} (h1 : o < 224) (h2 : 8 % a = 0) (h3 : o % a = 0) :
      (d.vars ℓ.dyn).locate 0 0 .param a (262144+o) = some (.byte parameter.name none o) := by
    rw [KDecoded.vars_none h.2.1,Vars.locate,show d.V.vars.filter (·.space == .param) = _ from h.1]
    simp [parameter,show 262144+o < 262368 by omega,h2,h3]
  have bound {j b : Nat} (hj : j < m) (hb' : b < k) : off+j*k+b < 224 := by
    have := Nat.mul_le_mul_right k hj
    rw [Nat.succ_mul,Nat.mul_comm m] at this
    omega
  let word (j : Nat) := (List.range k).map fun b => Loc.byte parameter.name none (off+j*k+b)
  have seq (j : Nat) (hj : j < m) :
      ((List.range k).mapM fun b => Warp.paramLoc d ℓ (262144+off+j*k+b)) = some (word j) := by
    apply mapM_some
    intro b hb'
    rw [Nat.add_assoc 262144, Nat.add_assoc 262144]
    exact here (bound hj (List.mem_range.1 hb')) (Nat.mod_one _) (Nat.mod_one _)
  refine ⟨(List.range m).map word,?_,by simp,?_,?_⟩
  · have hsize := Nat.mul_pos hk hm
    simp only [Env.elems,Warp.env_locate_param,here (show off < 224 by omega) ha ho,
      Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind]
    exact mapM_some fun j hj => seq j (List.mem_range.1 hj)
  · intro fp hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hf
    refine ⟨fun e => by have := congrArg List.length e; simp [word] at this; omega,?_⟩
    intro l hl
    obtain ⟨b,hb',rfl⟩ := List.mem_map.1 hl
    exact ⟨_,bound (List.mem_range.1 hj) (List.mem_range.1 hb'),rfl⟩
  · intro j hj
    rw [Warp.paramVal,seq j hj]
    exact field_value hd hc _ _

#print axioms field_elems

end Lachesis.Router
