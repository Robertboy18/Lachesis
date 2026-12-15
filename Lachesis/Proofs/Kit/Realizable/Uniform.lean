import Proofs.Kit.Realizable.Meetings
import Proofs.Kit.Realizable.LaneAlloc

/-!
# Warp geometry and argument agreement

A list of threads at one slot maps injectively into the lanes the
launch holds. At full size this gives a permutation of the lane range,
including when the last warp has fewer than 32 participants.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d} {t u : Th ℓ} {us : List (Th ℓ)}

theorem peers_same (h : a.slot t = a.slot u) :
    ((ℓ.prog d).env t).peers = ((ℓ.prog d).env u).peers := by
  simp only [KLaunch.prog,Phased.peers_eq,(a.slot_iff.mp h).2]

private theorem leads_iff (d : KDecoded) (t : Th ℓ) :
    ((ℓ.prog d).env t).leads = true ↔ t.2.val % 32 = 0 := by
  have hf : ((List.range 32).filter fun k => decide (t.2.val / 32 * 32 + k < ℓ.nthreads)) =
      (List.range 32).filter fun k => decide (k < ℓ.nthreads - t.2.val / 32 * 32) :=
    List.filter_congr fun k _ => by simp only [decide_eq_decide]; omega
  have h0 : (ℓ.env d t.1 t.2).lanes.testBit 0 = true := by
    rw [KLaunch.env_lanes,hf,range_filter_lt,sum_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    have := t.2.isLt
    omega
  have hfind : (List.finRange 32).find? (fun k => (ℓ.env d t.1 t.2).lanes.testBit k.val) = some 0 := by
    rw [List.finRange_succ,List.find?_cons]
    rw [Fin.val_zero,h0]
  simp only [KLaunch.prog,Env.leads,hfind,decide_eq_true_eq,Option.some.injEq]
  exact ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩

theorem warp_lanes (nd : us.Nodup) (slot : ∀ u ∈ us, a.slot u = a.slot t) :
    us.length < ((ℓ.prog d).env t).peers ∨
    ((∀ u, a.slot u = a.slot t → u ∈ us) ∧
      ((ℓ.prog d).env t).peers = us.length ∧
      (∃ v ∈ us, ∀ u ∈ us, ((ℓ.prog d).env u).leads = true ↔ u = v) ∧
      (us.map fun u => weight ((ℓ.prog d).env u)).sum = 32) := by
  let k := ((ℓ.prog d).env t).peers
  let lane (u : Th ℓ) := u.2.val % 32
  have hk : k = min 32 (ℓ.nthreads - 32 * (t.2.val / 32)) := by
    simp only [k,KLaunch.prog,Phased.peers_eq,Nat.mul_comm 32]
  have bound (u : Th ℓ) (hu : a.slot u = a.slot t) : lane u ∈ List.range k := by
    have := u.2.isLt
    have := (a.slot_iff.mp hu).2
    rw [List.mem_range,hk]
    unfold lane
    omega
  have inj (u v : Th ℓ) (hu : a.slot u = a.slot t) (hv : a.slot v = a.slot t)
      (he : lane u = lane v) : u = v := by
    obtain ⟨hc,hw⟩ := a.slot_iff.mp (hu.trans hv.symm)
    exact Prod.ext hc (Fin.ext (by unfold lane at he; omega))
  have hn : (us.map lane).Nodup :=
    nd.map_on (fun u hu v hv => inj u v (slot _ hu) (slot _ hv))
  have hs : us.map lane ⊆ List.range k := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact bound u (slot _ hu)
  rcases lt_or_ge us.length k with h|h
  · exact .inl h
  have all : List.range k ⊆ us.map lane := by
    intro i hi
    by_contra hm
    have hn' : (i :: us.map lane).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
    have hle := hn'.length_le_of_subset (List.cons_subset.mpr ⟨hi,hs⟩)
    simp only [List.length_cons,List.length_map,List.length_range] at hle
    omega
  have perm : (us.map lane).Perm (List.range k) :=
    (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr fun _ => ⟨@hs _,@all _⟩
  have live : 32 * (t.2.val / 32) < ℓ.nthreads := by have := t.2.isLt; omega
  refine .inr ⟨?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := List.mem_map.mp (all (bound u hu))
    exact inj _ _ (slot _ hv) hu he ▸ hv
  · simpa only [List.length_map,List.length_range,k] using perm.length_eq.symm
  · obtain ⟨v,hv,h0⟩ := List.mem_map.mp (all (List.mem_range.mpr (show 0 < k by omega)))
    refine ⟨v,hv,fun u hu => ?_⟩
    rw [leads_iff]
    exact ⟨fun he => inj u v (slot _ hu) (slot _ hv) (he.trans h0.symm),fun he => he.symm ▸ h0⟩
  · let f (j : Nat) := weight (ℓ.env d t.1 (32 * (t.2.val / 32) + j))
    have hw : us.map (fun u => weight ((ℓ.prog d).env u)) = (us.map lane).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      obtain ⟨hc,hq⟩ := a.slot_iff.mp (slot _ hu)
      have he : 32 * (t.2.val / 32) + lane u = u.2.val := by unfold lane; omega
      simp only [Function.comp_apply,f,KLaunch.prog,hc,he]
    rw [hw,(perm.map f).sum_eq,hk]
    exact Batch.warp live

/-! ## Agreement within a meeting

A passing instance check puts the lanes on the same line. Since the
launch writes are unmasked, the line is in the decoded body. Its
argument check covers the CTA barrier identifier and allocation size,
while Counts covers the count operand. Shared matrix addresses are
checked in the same CTA. -/

namespace Lane

variable {i j : Instr Reg} {x y : Nat} {ins : Offers}

structure Present (a : Cut ℓ d) (t : Th ℓ) (i : Instr Reg) (x : Nat) : Prop where
  active : ∃ g, ((ℓ.prog d).env t).code[(a.s t).pc]? = some (g,i) ∧
    g.eval ((ℓ.prog d).env t) (a.s t) = some true
  mask : i.mask ≠ none
  legal : legal ((ℓ.prog d).env t) (a.s t) x i

def Good (a : Cut ℓ d) (t : Th ℓ) (i : Instr Reg) (x : Nat) (ins : Offers) : Prop :=
  (MeetOk (a.s t) ins && check ((ℓ.prog d).env t) x ins i) = true

private theorem offered {q o} {p : Offer → Bool} (h : ins.all p) (he : ins q = some o) : p o := by
  have h := List.all_eq_true.mp h q (List.mem_finRange q)
  rw [he] at h
  exact h

theorem uniform (hc : Counts ℓ d) (slot : a.slot t = a.slot u)
    (ht : Present a t i x) (hu : Present a u j y)
    (ot : ins ((ℓ.prog d).env t).lane = some ⟨(a.s t).pc,x⟩)
    (ou : ins ((ℓ.prog d).env u).lane = some ⟨(a.s u).pc,y⟩)
    (yes : Good a t i x ins) :
    Good a u j y ins ∧ tick i = tick j ∧
      duty ((ℓ.prog d).env t) (a.s t) x i = duty ((ℓ.prog d).env u) (a.s u) y j := by
  simp only [Good,Bool.and_eq_true] at yes
  obtain ⟨site,chk⟩ := yes
  have pc : (a.s t).pc = (a.s u).pc := by
    exact (beq_iff_eq.mp (offered (p := fun o => o.site == (a.s t).pc) site ou)).symm
  have arg (h : ArgOk x ins) : x = y := by
    have left := offered (p := fun o => o.arg == x) h ot
    have right := offered (p := fun o => o.arg == x) h ou
    exact (beq_iff_eq.mp left).trans (beq_iff_eq.mp right).symm
  simp only [Cut.slot,KLaunch.prog,KLaunch.env,Front.threadEnv,Loc.meet.injEq] at slot
  obtain ⟨ct,warp,meets⟩ := slot
  obtain ⟨g,line,hgt⟩ := ht.active
  obtain ⟨f,line',hgu⟩ := hu.active
  rw [← pc] at line'
  obtain ⟨he,hit⟩ := ℓ.common_meeting (d := d) (c := t.1) (t := t.2)
    (c' := u.1) (t' := u.2) line line'
  cases he
  have site' : MeetOk (a.s u) ins := by
    unfold MeetOk at site ⊢
    rw [← pc]
    exact site
  unfold Good
  rw [site',Bool.true_and]
  refine ⟨?_,rfl,?_⟩
  · cases i <;> first
    | rfl
    | rw [← arg chk]; exact chk
    | erw [check,← Layout.matrix_tid (ℓ := ℓ) (d := d) (t := t.2) (u := u.2) _ ins ct]; exact chk
  · have tl := ht.legal
    have ul := hu.legal
    cases i <;> try rfl
    case bar b n w =>
      obtain ⟨v,hv,_⟩ := tl
      obtain ⟨v',hv',_⟩ := ul
      have eq := hc _ _ _ _ _ hit t u _ _ _ _ (Fin.ext ct) warp meets
        rfl pc (a.run t) (a.run u) hgt hgu v v' hv hv'
      rw [duty,duty,hv,hv',Option.getD_some,Option.getD_some,eq,arg chk]
    case alloc => rw [arg chk]; rfl

theorem Present.bar {b k wait} (ht : Present a t i x)
    (h : duty ((ℓ.prog d).env t) (a.s t) x i = .cta b k wait) :
    k % 32 = 0 ∧ (k = 0 → wait = true) := by
  have hl := ht.legal
  unfold duty at h
  split at h <;> try contradiction
  obtain ⟨v,hv,ok⟩ := hl
  rw [hv,Option.getD_some] at h
  cases h
  unfold Env.barCount at ok
  split at ok
  · rename_i he
    rw [he]
    cases wait <;> simp at ok ⊢
  · rename_i hn
    split at ok
    · exact ⟨by assumption,fun h => (hn h).elim⟩
    · cases ok

theorem Present.grant {k} (ht : Present a t i x)
    (h : duty ((ℓ.prog d).env t) (a.s t) x i = .grant k) : k ≤ 16 := by
  have hl := ht.legal
  unfold duty at h
  split at h <;> try contradiction
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hv,Option.getD_some] at h
  cases h
  have hb := (Layout.units_bound hv).2
  omega

end Lane

end Lachesis.Realizable
