import Proofs.Exist.Meetings
import Proofs.Exist.LaneAlloc

/-!
# Warp geometry and argument agreement

A list of threads at one slot maps injectively into the lanes the
launch holds. At full size this gives a permutation of the lane range,
including when the last warp has fewer than 32 participants.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} {t u : Th} {us : List Th}

theorem bits_same (h : a.slot t = a.slot u) (q : Fin 32) :
    (P.env t).lanes.testBit q.val = (P.env u).lanes.testBit q.val := by
  apply Bool.eq_iff_iff.mpr
  rw [a.fit.lanes,a.fit.lanes]
  exact exists_congr fun v => and_congr
    ⟨fun hv => a.slot_iff.mp (h.symm.trans (a.slot_iff.mpr hv)),
      fun hv => a.slot_iff.mp (h.trans (a.slot_iff.mpr hv))⟩ Iff.rfl

theorem peers_same (h : a.slot t = a.slot u) : (P.env t).peers = (P.env u).peers := by
  unfold Env.peers
  rw [funext (bits_same h)]

theorem warp_lanes (nd : us.Nodup) (slot : ∀ u ∈ us, a.slot u = a.slot t) :
    us.length < (P.env t).peers ∨
    ((∀ u, a.slot u = a.slot t → u ∈ us) ∧
      (P.env t).peers = us.length ∧
      (∃ v ∈ us, ∀ u ∈ us, (P.env u).leads = true ↔ u = v) ∧
      (us.map fun u => weight (P.env u)).sum = 32) := by
  let lanes := (List.finRange 32).filter fun q => (P.env t).lanes.testBit q.val
  let lane (u : Th) := (P.env u).lane
  have bound (u : Th) (hu : a.slot u = a.slot t) : lane u ∈ lanes :=
    List.mem_filter.mpr ⟨List.mem_finRange _,(a.fit.lanes t (lane u)).mpr
      ⟨u,a.slot_iff.mp hu.symm,rfl⟩⟩
  have inj (u v : Th) (hu : a.slot u = a.slot t) (hv : a.slot v = a.slot t)
      (he : lane u = lane v) : u = v :=
    a.unique (hu.trans hv.symm) he
  have hn : (us.map lane).Nodup :=
    nd.map_on (fun u hu v hv => inj u v (slot _ hu) (slot _ hv))
  have hs : us.map lane ⊆ lanes := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact bound u (slot _ hu)
  rcases lt_or_ge us.length lanes.length with h|h
  · exact .inl h
  have all : lanes ⊆ us.map lane := by
    intro i hi
    by_contra hm
    have hn' : (i :: us.map lane).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
    have hle := hn'.length_le_of_subset (List.cons_subset.mpr ⟨hi,hs⟩)
    simp only [List.length_cons,List.length_map] at hle
    omega
  have len : lanes.length = us.length := le_antisymm h (by
    simpa only [List.length_map] using hn.length_le_of_subset hs)
  have limit : lanes.length ≤ 32 := by
    simpa only [List.length_finRange] using
      (List.length_filter_le (fun q => (P.env t).lanes.testBit q.val) (List.finRange 32))
  have live := bound t rfl
  obtain ⟨q,hq,hfirst⟩ : ∃ q ∈ lanes, lanes.head? = some q := by
    cases eq : lanes with
    | nil => rw [eq] at live; cases live
    | cons => exact ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (all hq)
  have lead (u) (hu : u ∈ us) : (P.env u).leads = true ↔ u = v := by
    rw [Env.leads,funext (bits_same (slot _ hu)),← List.head?_filter,decide_eq_true_eq]
    change lanes.head? = some (lane u) ↔ _
    rw [hfirst,← he,Option.some.injEq]
    exact ⟨fun eq => inj u v (slot _ hu) (slot _ hv) eq.symm,fun eq => eq ▸ rfl⟩
  refine .inr ⟨?_,len,⟨v,hv,lead⟩,?_⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := List.mem_map.mp (all (bound u hu))
    exact inj _ _ (slot _ hv) hu he ▸ hv
  · have hp := List.perm_cons_erase hv
    have neq := (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
    have rest : (us.erase v).map (fun u => weight (P.env u)) =
        (us.erase v).map (fun _ => 1) := by
      apply List.map_congr_left
      intro u hu
      have hne : u ≠ v := by rintro rfl; contradiction
      simp [weight,lead u (List.mem_of_mem_erase hu),hne]
    have hv' : (P.env v).peers = lanes.length := peers_same (slot _ hv)
    rw [(hp.map _).sum_eq,List.map_cons,List.sum_cons,rest,List.map_const',List.sum_replicate_nat,
      weight,ite_eq_left ((lead v hv).mpr rfl),hv']
    have := hp.length_eq
    rw [List.length_cons] at this
    omega

/-! ## Agreement within a meeting

A passing instance check puts the lanes on the same line. The
argument check covers the CTA barrier identifier and allocation size,
while Counts covers the count operand. Shared matrix addresses are
checked in the same CTA. -/

namespace Lane

variable {i j : Instr R} {x y : Nat} {ins : Offers}

structure Present (a : Cut P) (t : Th) (i : Instr R) (x : Nat) : Prop where
  active : ∃ g, (P.env t).code[(a.s t).pc]? = some (g,i) ∧
    g.eval (P.env t) (a.s t) = some true
  mask : i.mask ≠ none
  legal : legal (P.env t) (a.s t) x i

def Good (a : Cut P) (t : Th) (i : Instr R) (x : Nat) (ins : Offers) : Prop :=
  (MeetOk (a.s t) ins && check (P.env t) x ins i) = true

private theorem offered {q o} {p : Offer → Bool} (h : ins.all p) (he : ins q = some o) : p o := by
  have h := List.all_eq_true.mp h q (List.mem_finRange q)
  rw [he] at h
  exact h

theorem uniform (hc : Counts P) (slot : a.slot t = a.slot u)
    (ht : Present a t i x) (hu : Present a u j y)
    (ot : ins (P.env t).lane = some ⟨(a.s t).pc,x⟩)
    (ou : ins (P.env u).lane = some ⟨(a.s u).pc,y⟩)
    (yes : Good a t i x ins) :
    Good a u j y ins ∧ tick i = tick j ∧
      duty (P.env t) (a.s t) x i = duty (P.env u) (a.s u) y j := by
  simp only [Good,Bool.and_eq_true] at yes
  obtain ⟨site,chk⟩ := yes
  have pc : (a.s t).pc = (a.s u).pc := by
    exact (beq_iff_eq.mp (offered (p := fun o => o.site == (a.s t).pc) site ou)).symm
  have arg (h : ArgOk x ins) : x = y := by
    have left := offered (p := fun o => o.arg == x) h ot
    have right := offered (p := fun o => o.arg == x) h ou
    exact (beq_iff_eq.mp left).trans (beq_iff_eq.mp right).symm
  have warp := a.slot_iff.mp slot
  have meets := (a.sync slot).1
  obtain ⟨code,matrix,_⟩ := a.fit.shared _ _ warp
  obtain ⟨g,line,hgt⟩ := ht.active
  obtain ⟨f,line',hgu⟩ := hu.active
  rw [← pc,← code,line] at line'
  cases line'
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
    | rw [check,← matrix]; exact chk
  · have tl := ht.legal
    have ul := hu.legal
    cases i <;> try rfl
    case bar b n w =>
      obtain ⟨v,hv,_⟩ := tl
      obtain ⟨v',hv',_⟩ := ul
      have eq := hc t u _ _ _ _ _ warp line _ _ _ _ meets
        rfl pc (a.run t) (a.run u) hgt hgu v v' hv hv'
      rw [duty,duty,hv,hv',Option.getD_some,Option.getD_some,eq,arg chk]
    case alloc => rw [arg chk]; rfl

theorem Present.bar {b k wait} (ht : Present a t i x)
    (h : duty (P.env t) (a.s t) x i = .cta b k wait) :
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

end Lane

end Lachesis.Exist
