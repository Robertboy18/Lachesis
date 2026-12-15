import Proofs.FA4.Staging.Trace

/-!
# The output lane's four-word vector

The order within each vector comes from the model's element list. At a fixed half tile and pass, each byte determines a lane, instruction, word and byte of that word.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c t g j k byte : Nat}

theorem xor8 {a b : Nat} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 := by
  have h : ∀ a b : Fin 8, a.val ^^^ b.val < 8 := by decide
  exact h ⟨a,ha⟩ ⟨b,hb⟩

theorem vectorBase.bounds (t : Nat) (hj : j < 16) (g : Nat) :
    oBase g ≤ vectorBase t g j ∧ vectorBase t g j + 16 ≤ oBase g + 32768 ∧ vectorBase t g j % 16 = 0 := by
  have := xor8 (Nat.mod_lt t (by decide : 0 < 8)) (Nat.mod_lt j (by decide : 0 < 8))
  unfold vectorBase oBase
  omega

theorem vector_step (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hg : g < 2) (hj : j < 16)
    {s : TState Reg} {a : Src Reg} {xs : List (Src Reg)}
    (ha : s.val (ℓ.env d c t) a = some (1024+vectorBase t g j))
    (hn : xs.length = 4) (hx : (xs.mapM (s.val (ℓ.env d c t))).isSome) :
    ∃ r, Instr.step (ℓ.env d c t) s (.st .weak (.sp .shared) 4 a xs) () = some (r,s.adv) ∧
      Vector c (vectorBase t g j) r := by
  let sh := vectorBase t g j
  obtain ⟨-,hsh,hal⟩ := vectorBase.bounds t hj g
  have hbound : sh + 16 ≤ 232448 := by unfold sh; unfold oBase at hsh; omega
  have hloc := locate_shared hd hc (Or.inl rfl) c t (by omega : sh < 232448)
    (by decide : 1024 % 16 = 0) hal
  have he : (ℓ.env d c t).elems (.sp .shared) 4 4 (1024+sh) =
      some ((List.range 4).map (word c sh)) := by
    unfold Env.elems
    simp only [show 4*4 = 16 by rfl, hloc, Option.isSome_some, guard, ↓reduceIte,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    apply mapM_some
    intro i hi
    apply mapM_some
    intro j hj
    rw [List.mem_range] at hi hj
    rw [Nat.add_assoc 1024 sh (i*4), Nat.add_assoc 1024]
    exact locate_shared hd hc (Or.inl rfl) c t (by omega : sh+i*4+j < 232448) (by decide : 1024 % 1 = 0) (Nat.mod_one _)
  obtain ⟨vs,hvs⟩ := Option.isSome_iff_exists.mp hx
  have hv := (mapM_getElem? hvs).1.trans hn
  change s.val _ _ = some (1024+sh) at ha
  simp only [Instr.step,ha,hn,he,hvs,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, and_true, exists_eq_left']
  refine ⟨rfl,_,rfl,by simp [hv],?_⟩
  intro k hk
  have hkv : k < vs.length := by omega
  exact ⟨vs[k] % 2 ^ (8*4), by simp [hk,hkv,sh]⟩

private theorem twice {a b : Nat} (ha : a < 8) (hb : b < 8) : a ^^^ (a ^^^ b) = b := by
  have h : ∀ a b : Fin 8, a.val ^^^ (a.val ^^^ b.val) = b.val := by decide
  exact h ⟨a,ha⟩ ⟨b,hb⟩

theorem vectorBase.cover {n : Nat} (hn : oBase g ≤ n) (he : n < oBase g+32768) :
    ∃ t j k b, t/128 = 2 ∧ j < 16 ∧ k < 4 ∧ b < 4 ∧ vectorBase t g j+k*4+b = n := by
  let x := n-oBase g
  have hx : x < 32768 := by unfold x; omega
  let t := 256+x/128%128
  let u := t%8 ^^^ (x/16%8)
  have hu : u < 8 := xor8 (by omega) (by omega)
  refine ⟨t,8*(x/16384)+u,x/4%4,x%4,by unfold t; omega,by omega,by omega,by omega,?_⟩
  have h : t%8 ^^^ ((8*(x/16384)+u)%8) = x/16%8 := by
    rw [show (8*(x/16384)+u)%8 = u by omega]
    exact twice (by omega) (by omega)
  unfold vectorBase
  rw [h]
  have ht : t%128 = x/128%128 := by unfold t; omega
  have := show x = n-oBase g from rfl
  omega

theorem vectorBase.unique {t' j' k' b b' : Nat}
    (ht : t/128 = 2) (ht' : t'/128 = 2)
    (hk : k < 4) (hk' : k' < 4) (hb : b < 4) (hb' : b' < 4)
    (he : vectorBase t g j+k*4+b = vectorBase t' g j'+k'*4+b') :
    t = t' ∧ j = j' ∧ k = k' := by
  have hu : t%8 ^^^ j%8 < 8 := xor8 (by omega) (by omega)
  have hv : t'%8 ^^^ j'%8 < 8 := xor8 (by omega) (by omega)
  unfold vectorBase at he
  obtain rfl : t = t' := by omega
  have h : t%8 ^^^ j%8 = t%8 ^^^ j'%8 := by omega
  have hm : j%8 = j'%8 := by
    rw [← twice (a := t%8) (b := j%8) (by omega) (by omega),h,twice (by omega) (by omega)]
  omega

end Lachesis.FA4.Staging
