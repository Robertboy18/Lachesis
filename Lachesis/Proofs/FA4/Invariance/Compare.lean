import Proofs.FA4.Invariance.Product
import Proofs.FA4.Invariance.Padding

/-!
# Comparing two FA4 streams

Follow the key blocks of one logical query row in visit order. The
tapes, reads, schedules and rescaling ballots can differ. At each
boundary compare the saved maximum, the denominator and one PV word.
Input agreement is required only at the row's batch index.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)

/-- Logical equality at one batch index. Read the half words through
each launch's own maps. No equality of addresses, storage outside the
logical extent, batch count or persistent grid is required. -/
structure SameBatch (d : KDecoded) (ℓ ℓ' : KLaunch) (b : Nat) : Prop where
  queries : seqQ ℓ = seqQ ℓ'
  keyLength : seqK ℓ = seqK ℓ'
  headCount : heads ℓ = heads ℓ'
  scale : arg ℓ 9 0 4 = arg ℓ' 9 0 4
  Q : ∀ h < heads ℓ, ∀ i < seqQ ℓ, ∀ k < 128, word16 ℓ d 5 [k,i,h,b] = word16 ℓ' d 5 [k,i,h,b]
  K : ∀ h < heads ℓ, ∀ j < seqK ℓ, ∀ k < 128, word16 ℓ d 6 [k,j,h,b] = word16 ℓ' d 6 [k,j,h,b]
  V : ∀ h < heads ℓ, ∀ j < seqK ℓ, ∀ e < 128, word16 ℓ d 7 [e,j,h,b] = word16 ℓ' d 7 [e,j,h,b]

variable {ℓ ℓ' : KLaunch} {d : KDecoded} {E E' : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {G' : Exec (ids (Thread ℓ') Nat Nat Loc) E'}
  {φ : Nat → List Nat → Nat} {i e h b k : Nat}

theorem SameBatch.keys (q : SameBatch d ℓ ℓ' b) : FA4.keys ℓ = FA4.keys ℓ' := by
  unfold FA4.keys keyBlocks
  rw [show arg ℓ 1 0 4 = arg ℓ' 1 0 4 from q.keyLength]

theorem SameBatch.bound (q : SameBatch d ℓ ℓ' b) (hi : i < seqQ ℓ) (hh : h < heads ℓ)
    (hk : κ f16 0 ℓ d (seqK ℓ) i h b ≤ 2^10) :
    ∀ j < seqK ℓ', Out.scale ℓ' * size f16 0 ℓ' d i j h b ≤ 2^10 := by
  intro j hj
  rw [← q.keyLength] at hj
  have he : size f16 0 ℓ d i j h b = size f16 0 ℓ' d i j h b := by
    simp only [size_half]
    apply Finset.sum_congr rfl
    intro k hmem
    have hk := Finset.mem_range.mp hmem
    simp only [input,q.Q h hh i hi k hk,q.K h hh j hj k hk]
  rw [← he,Out.scale,← q.scale]
  exact (le_maxOver (f := fun j => Out.scale ℓ * size f16 0 ℓ d i j h b) hj).trans hk

namespace Exact.Track

variable (a : Track d φ G i h b) (a' : Track d φ G' i h b)
  (q : SameBatch d ℓ ℓ' b) (hi : i < seqQ ℓ) (hh : h < heads ℓ) (hz : a.B.z = a'.B.z)

include q hi hh hz in
theorem inputs (hk : k < 128) : a.X k = a'.X k := by
  rw [a.mask _ hk,a'.mask _ hk,← hz,← q.keys,← q.keyLength]
  split
  next hj =>
    have h₁ := a.score hk
    have h₂ := a'.score hk
    rw [← hz,← q.keys] at h₂
    rw [Numerics.chain_congr (a' := fun u => word16 ℓ' d 5 [u,i,h,b])
      (b' := fun u => word16 ℓ' d 6 [u,128*(keys ℓ-1-a.B.z)+k,h,b])
      (q.Q h hh i hi) (q.K h hh _ hj)] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  rfl

include q hi hh hz in
theorem center (ho : a.s.old = a'.s.old) :
    a.s.m = a'.s.m ∧ a.s.factor = a'.s.factor ∧ a.s.offset = a'.s.offset := by
  obtain ⟨u,hp,hf,hsel⟩ := a.branch
  obtain ⟨v,hp',-,hsel'⟩ := a'.branch
  rw [← hz,← ho] at hp'
  have hpeak := Exact.peak hp hp' (fun _ hk => inputs a a' q hi hh hz hk) hf
  subst v
  rw [← hz,← ho,← q.scale] at hsel'
  have both : a.s.m = a'.s.m ∧ a.s.factor = a'.s.factor := by
    split at hsel
    next h =>
      rw [ite_eq_left h] at hsel'
      exact ⟨hsel.1.trans hsel'.1.symm,hsel.2.trans hsel'.2.symm⟩
    next h =>
      rw [ite_eq_right h] at hsel'
      obtain ⟨d₁,t₁,hs,hf,hm,hx,hy⟩ := hsel
      obtain ⟨d₂,t₂,hs',-,hm',hx',hy'⟩ := hsel'
      have ed := Exact.finite hs hs' rfl hf
      subst d₂
      have et := Exact.mul hm hm' rfl rfl (Float.f32_pos a.hv.scale).1 hf
      subst t₂
      exact ⟨hx.trans hx'.symm,hy.trans hy'.symm⟩
  obtain ⟨_,hm,hs,hf⟩ := a.bias
  obtain ⟨_,hm',hs',-⟩ := a'.bias
  rw [← both.1,← q.scale] at hm'
  have hv := decoded hm hm' rfl
  exact ⟨both.1,both.2,Exact.finite hs hs' (by simp only [List.map_cons,List.map_nil,hv]) hf⟩

include q hi hh hz in
theorem weights (hn : a.s.offset = a'.s.offset) (hj : k < 128) : a.s.P32 k = a'.s.P32 k := by
  by_cases hl : 128*(keys ℓ-1-a.B.z)+k < seqK ℓ
  · obtain ⟨u,hf,hfin,hu,hx⟩ := a.exponential hj hl
    obtain ⟨u',hf',-,-,hx'⟩ := a'.exponential hj (by rwa [← hz,← q.keys,← q.keyLength])
    rw [← inputs a a' q hi hh hz hj,← q.scale,← hn] at hf'
    have he := Exact.finite hf hf' rfl hfin
    split at hx
    next hem =>
      rw [ite_eq_left hem] at hx'
      have h := cubic hx hx' (by omega : k%2 < 2) he hfin hu
      split at h
      · rwa [show 2*(k/2) = k by omega] at h
      · rwa [show 2*(k/2)+1 = k by omega] at h
    next hem =>
      rw [ite_eq_right hem,← hz,← he] at hx'
      exact hx.trans hx'.symm
  · exact ((a.prob hj).2.2.2 hl).trans
      ((a'.prob hj).2.2.2 (by rwa [← hz,← q.keys,← q.keyLength])).symm

include q hi hh hz in
theorem advance (he : e < 128) (ho : a.s.old = a'.s.old) (hp : a.s.prev = a'.s.prev)
    (carry : a.s.factor = a'.s.factor → a.s.O e = a'.s.O e) :
    a.s.m = a'.s.m ∧ a.s.sum = a'.s.sum ∧
      ∃ w, a.written e w ∧ a'.written e w ∧ (f32.ex false w).fin = true ∧ |val f32 w| ≤ 2^45 := by
  obtain ⟨hm,ha,hn⟩ := a.center a' q hi hh hz ho
  have hP := fun k hk => weights a a' q hi hh hz hn (k:=k) hk
  obtain ⟨p,w,hp₁,h₁,hw,hf,hb,hs,-⟩ := a.product he
  obtain ⟨p',w',hp₂,h₂,hw',-⟩ := a'.product he
  obtain ⟨_,_,-,soft⟩ := a.inv.softmax
  obtain ⟨_,_,-,soft'⟩ := a'.inv.softmax
  have hsum := soft'.total
  rw [← ha,← hp,← hz] at hsum
  refine ⟨hm,Exact.sum soft.total hsum hP hs,w,hw,?_,hf,hb⟩
  have ep (k) (hk : k < 128) : p' k = p k := by
    obtain ⟨y,hy,hk₁⟩ := hp₁ k hk
    obtain ⟨z,hz,hk₂⟩ := hp₂ k hk
    rw [← hP _ (by omega),← hP _ (by omega)] at hz
    rw [hk₁,hk₂]
    symm
    apply Exact.half hy hz (by omega : k%2 < 2) rfl
    rw [show (if k%2 = 0 then a.s.P32 (2*(k/2)) else a.s.P32 (2*(k/2)+1)) = a.s.P32 k by
      split <;> congr 1 <;> omega]
    exact (a.prob hk).1
  rw [← hz,← q.keys,← carry ha] at h₂
  rw [Numerics.chain_congr (a':=p) ep (fun _ _ => rfl)] at h₂
  rw [Numerics.chain_padding (b' := fun k => word16 ℓ' d 7 [e,128*(keys ℓ-1-a.B.z)+k,h,b])
    (fun k hk => (a.converted (p:=p) hk (hp₁ k hk)).1)
    (fun _ _ => a.hv.finite 7 (by simp) _) (fun _ _ => a'.hv.finite 7 (by simp) _)
    (fun k hk => or_iff_not_imp_left.mpr (fun ne =>
      (a.converted (p:=p) hk (hp₁ k hk)).2 (fun hl => ne (q.V h hh _ hl e he))))] at h₁
  rw [Option.some.inj (h₁.symm.trans h₂)]
  exact hw'

include q hi hh hz in
theorem agree (he : e < 128) :
    a.s.m = a'.s.m ∧ a.s.sum = a'.s.sum ∧
      ∃ w, a.written e w ∧ a'.written e w ∧ (f32.ex false w).fin = true ∧ |val f32 w| ≤ 2^45 := by
  induction z : a.B.z generalizing a a' with
  | zero =>
    obtain ⟨ho,hp,-,hw,-⟩ := a.inv.base a.hv z
    obtain ⟨ho',hp',-,hw',-⟩ := a'.inv.base a'.hv (hz.symm.trans z)
    exact a.advance a' q hi hh hz he (ho.trans ho'.symm) (hp.trans hp'.symm)
      (fun _ => (hw e he).trans (hw' e he).symm)
  | succ n ih =>
    obtain ⟨r,hr,ho,hp,hw⟩ := a.before (by omega)
    obtain ⟨r',hr',ho',hp',hw'⟩ := a'.before (by omega)
    obtain ⟨hm,hs,w,h₁,h₂,hf,-⟩ := ih r r' (by omega) (by omega)
    refine a.advance a' q hi hh hz he (ho.trans (hm.trans ho'.symm))
      (hp.trans (hs.trans hp'.symm)) (fun ha => ?_)
    have h₂' := hw' e he w h₂
    rw [← ha] at h₂'
    have hf' := (a.inv.centered a.H a.hv a.page rfl a.hi le_rfl a.budget).1
    exact Exact.carry (r.width h₁) hf hf' (hw e he w h₁) h₂'

#print axioms agree

end Exact.Track
end Lachesis.FA4.Out
