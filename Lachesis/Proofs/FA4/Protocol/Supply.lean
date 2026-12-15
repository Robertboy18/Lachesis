import Proofs.FA4.Protocol.Slot

/-! # Contributors of the phase a least pending wait needs -/

namespace Lachesis.FA4.Protocol

def Slot.Valid : Slot → Prop
  | .elect warp _ => warp < 16
  | .lane t _ => t < 512

def arriveStage : Site → Nat
  | .bar .. => 2
  | _ => 0

def waitStage : Site → Nat
  | .bar .. => 3
  | _ => 1

open Lachesis.Exec.Protocol

set_option maxHeartbeats 1500000

set_option quotPrecheck false in
local notation "SuppliedBy(" x "," n "," k "," t "," p "," s "," w "," m "," j ")" =>
  Slot.Valid x ∧ ∀ u win q, Slot.Fits u win q x →
    ∃ a, siteAt n k u win q = some a ∧ a.sends = some (w,m,j) ∧
      Earlier n k (u/32) q (arriveStage a) (t/32) p (waitStage s)

set_option quotPrecheck false in
local notation "Supplied(" n "," k "," t "," p "," s "," w "," m "," j ")" =>
  SuppliedBy(slot n k w m j, n,k,t,p,s,w,m,j)

variable {n k t i h pc m j b : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}

private theorem lane_supply {u : Nat} {q : Point} (hu : u < 512)
    (ha : ∀ win, ∃ a, siteAt n k u win q = some a ∧ a.sends = some (w,m,j) ∧
      Earlier n k (u/32) q (arriveStage a) (t/32) p (waitStage s)) :
    SuppliedBy(Slot.lane u q,n,k,t,p,s,w,m,j) := by
  refine ⟨hu, ?_⟩
  rintro _ win _ ⟨rfl,rfl⟩
  exact ha win

private theorem elect_supply {warp : Nat} {q : Point} (hw : warp < 16)
    (ha : ∀ u, u/32 = warp → ∃ a, siteAt n k u true q = some a ∧ a.sends = some (w,m,j) ∧
      Earlier n k warp q (arriveStage a) (t/32) p (waitStage s)) :
    SuppliedBy(Slot.elect warp q,n,k,t,p,s,w,m,j) := by
  refine ⟨hw, ?_⟩
  rintro u _ _ ⟨hu,rfl,rfl⟩
  simpa only [hu] using ha u hu

private theorem tile_epoch (hi : i+1 ≤ n) (warp stage : Nat) :
    epoch n k warp ⟨i+1,h,pc⟩ stage =
      2 + 8*(i*(k+1)) + tileTime k warp h pc := by
  simp [epoch, hi]

private theorem earlier_tile {i' h' pc' u v a r : Nat}
    (hi' : i'+1 ≤ n) (hii : i ≤ i')
    (ht : i = i' → tileTime k u h pc < tileTime k v h' pc') :
    Earlier n k u ⟨i+1,h,pc⟩ a v ⟨i'+1,h',pc'⟩ r := by
  left
  have hi : i+1 ≤ n := by omega
  by_cases he : i = i'
  · rw [tile_epoch hi, tile_epoch hi', he]
    exact Nat.add_lt_add_left (ht he) _
  have hb := epoch_lt ⟨i+1,h,pc⟩ k u a hi
  dsimp only at hb
  have hm := Nat.mul_le_mul_right (k+1) (show i+1 ≤ i' by omega)
  rw [tile_epoch hi']
  omega

private theorem earlier_drain {u v a r pc' : Nat} (hi : i+1 ≤ n) :
    Earlier n k u ⟨i+1,h,pc⟩ a v ⟨n+1,0,pc'⟩ r := by
  left
  have hb := epoch_lt ⟨i+1,h,pc⟩ k u a hi
  dsimp only at hb
  have hm := Nat.mul_le_mul_right (k+1) hi
  conv_rhs => simp [epoch, show ¬n+1 ≤ n by omega]
  omega

private theorem earlier_entry {u v a r pc' : Nat} (hi : i+1 ≤ n) :
    Earlier n k u ⟨0,0,pc⟩ a v ⟨i+1,h,pc'⟩ r := by
  left
  rw [tile_epoch hi]
  exact lt_of_lt_of_le (epoch_lt ⟨0,0,pc⟩ k u a (Nat.zero_le n))
    (by simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; omega)

private theorem index_lt (hi : i+1 ≤ n) (hh : h < k) : i*k+h < n*k := by
  have hm := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at hm
  omega

private theorem index_order {i' h' : Nat} (hh' : h' ≤ k)
    (hlt : i*k+h < i'*k+h') : i < i' ∨ i = i' ∧ h < h' := by
  have hle : i ≤ i' := by
    by_contra hn
    have hm := Nat.mul_le_mul_right k (show i'+1 ≤ i by omega)
    rw [Nat.succ_mul] at hm
    omega
  rcases Nat.lt_or_eq_of_le hle with hl | rfl
  · exact .inl hl
  · exact .inr ⟨rfl, by omega⟩

local macro "check_site" : tactic =>
  `(tactic| simp (disch := first | assumption | rfl | omega) only
    [siteAt, Point.outer, Point.inner, Point.pc, Site.tile, Site.stage, Site.entry, Site.drain,
      Site.loader, Site.mma, Site.softmax, Site.correction, Site.epilogue, Nat.add_sub_cancel,
      ite_true, ite_false, ite_eq_left, ite_eq_right] <;> rfl)

private theorem entry_zero (hj : j < 512) :
    Supplied(n,k,t,entryPt,.bar 0 0 true 0 t,.bar 0,0,j) := by
  apply lane_supply hj
  intro win
  refine ⟨.bar 0 0 true 0 j, by unfold entryPt; check_site, rfl, ?_⟩
  right
  refine ⟨?_, .inr ⟨rfl, by change 2 < 3; decide⟩⟩
  simp (disch := omega) [entryPt, epoch, splitAt, arriveStage, waitStage]
  split_ifs <;> omega

private theorem entry_two {pc : Nat}
    (hpc : pc = (if t < 256 then 1114 else if t < 384 then 3461 else 558))
    (hj : j < 416) :
    Supplied(n,k,t,(⟨0,0,pc⟩ : Point),.bar 2 416 true 0 t,.bar 2,0,j) := by
  subst pc
  simp only [slot, namedSlot, Nat.reduceEqDiff, ite_false, ite_true]
  apply lane_supply (by omega)
  intro win
  refine ⟨.bar 2 416 true 0 j, ?_, rfl, ?_⟩
  · by_cases hj₀ : j < 256
    · simp only [hj₀, ite_true]
      check_site
    by_cases hj₁ : j < 384
    · simp only [hj₀, hj₁, ite_false, ite_true]
      check_site
    simp only [hj₀, hj₁, ite_false]
    check_site
  · have cut (u : Nat) :
        (if u/32 < 8 then 1114 else if u/32 < 12 then 3461 else 558) =
          (if u < 256 then 1114 else if u < 384 then 3461 else 558) := by
      split_ifs <;> omega
    left
    simp [epoch, splitAt, cut, arriveStage, waitStage]

private theorem drain_two (ht : t/32 = 12) (hj : j < 416) :
    Supplied(n,k,t,(⟨n+1,0,1107⟩ : Point),.bar 2 416 true 1 t,.bar 2,1,j) := by
  simp only [slot, namedSlot, Nat.reduceEqDiff, ite_false, ite_true]
  apply lane_supply (by omega)
  intro win
  have hn : ¬n+1 ≤ n := by omega
  have cut (u : Nat) :
      (if u/32 < 8 then 3456 else if u/32 < 12 then 4800 else 1107) =
        (if u < 256 then 3456 else if u < 384 then 4800 else 1107) := by
    split_ifs <;> omega
  by_cases hj₀ : j < 256
  · simp only [hj₀, ite_true]
    refine ⟨.bar 2 416 false 1 j, by check_site, rfl, .inl ?_⟩
    simp [epoch, hn, ht, cut, hj₀, splitAt, arriveStage, waitStage]
  by_cases hj₁ : j < 384
  · simp only [hj₀, hj₁, ite_false, ite_true]
    refine ⟨.bar 2 416 false 1 j, by check_site, rfl, .inl ?_⟩
    simp [epoch, hn, ht, cut, hj₀, hj₁, splitAt, arriveStage, waitStage]
  simp only [hj₀, hj₁, ite_false]
  refine ⟨.bar 2 416 true 1 j, by check_site, rfl, .inl ?_⟩
  simp [epoch, hn, ht, cut, hj₀, hj₁, splitAt, arriveStage, waitStage]

private theorem copy_slot {r : Nat} :
    slot n k (.mb (Site.ring 32 r)) (r/3) j = copySlot k r j := by
  let b := Site.ring 32 r
  have hb : 32 ≤ b ∧ b < 56 := by dsimp [b, Site.ring]; omega
  have h : 3*(r/3)+(b-32)/8 = r := by dsimp [b, Site.ring]; omega
  change slot n k (.mb b) (r/3) j = _
  simp only [slot, ite_eq_right (show b ≠ 0 by omega), ite_eq_right (show b ≠ 8 by omega),
    ite_eq_right (show ¬b < 32 by omega), ite_eq_left hb.2, h]

private theorem release_slot {r : Nat} :
    slot n k (.mb (Site.ring 56 r)) (r/3) j = releaseSlot k r := by
  let b := Site.ring 56 r
  have hb : 56 ≤ b ∧ b < 80 := by dsimp [b, Site.ring]; omega
  have h : 3*(r/3)+(b-56)/8 = r := by dsimp [b, Site.ring]; omega
  change slot n k (.mb b) (r/3) j = _
  simp only [slot, ite_eq_right (show b ≠ 0 by omega), ite_eq_right (show b ≠ 8 by omega),
    ite_eq_right (show ¬b < 32 by omega), ite_eq_right (show ¬b < 56 by omega),
    ite_eq_left hb.2, h]

private theorem ring_sender_indices {r : Nat} (hk : 0 < k) (hr : r/2 < n*k) :
    (r/2)/k+1 ≤ n ∧ (r/2)%k < k ∧ (r/2)/k*k+(r/2)%k = r/2 := by
  refine ⟨?_, Nat.mod_lt _ hk, ?_⟩
  · apply Nat.succ_le_of_lt
    exact (Nat.div_lt_iff_lt_mul hk).mpr hr
  · simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div (r/2) k

set_option maxHeartbeats 1000000 in
private theorem ring_copy {r : Nat} (hk : 0 < k) (hr : r/2 < n*k) (hj : j < 3)
    (he : ∀ pc', Earlier n k 14 ⟨(r/2)/k+1,(r/2)%k,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb (Site.ring 32 r),r/3,j) := by
  rw [copy_slot]
  obtain ⟨hi,hh,hd⟩ := ring_sender_indices hk hr
  unfold copySlot
  dsimp only
  generalize (r/2)/k = i at *
  generalize (r/2)%k = h at *
  split_ifs <;>
    (apply elect_supply (by decide)
     intro u hu
     refine ⟨?_, ?_, ?_, ?_⟩
     rotate_left
     · check_site
     · have hk' : r%2 = 0 → 2*(i*k+h) = r := by omega
       have hv' : r%2 ≠ 0 → 2*(i*k+h)+1 = r := by omega
       first
       | rw [Site.sends, hk' (by assumption)]; simp; omega
       | rw [Site.sends, hv' (by assumption)]; simp; omega
     · exact he _)

set_option maxHeartbeats 600000 in
private theorem ring_release {r : Nat} (hk : 0 < k) (hr : r/2 < n*k) (hj : j = 0)
    (he : ∀ pc', Earlier n k 12 ⟨(r/2)/k+1,(r/2)%k+r%2,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb (Site.ring 56 r),r/3,j) := by
  subst j
  rw [release_slot]
  obtain ⟨hi,hh,hd⟩ := ring_sender_indices hk hr
  unfold releaseSlot
  dsimp only
  generalize (r/2)/k = i at *
  generalize (r/2)%k = h at *
  by_cases hp : r%2 = 0
  · have hr' : 2*(i*k+h) = r := by omega
    simp only [hp, Nat.add_zero] at he
    simp only [hp, ite_true]
    split_ifs <;>
      (apply elect_supply (by decide)
       intro u hu
       refine ⟨?_, ?_, ?_, ?_⟩
       rotate_left
       · check_site
       · rw [Site.sends, hr']
       · exact he _)
  have hp' : r%2 = 1 := by omega
  have hr' : 2*(i*k+(h+1))-1 = r := by omega
  simp only [hp', Nat.reduceEqDiff, ite_false] at he ⊢
  split_ifs <;>
    (apply elect_supply (by decide)
     intro u hu
     refine ⟨?_, ?_, ?_, ?_⟩
     rotate_left
     · check_site
     · rw [Site.sends, hr']
     · exact he _)

/-- The preceding phase of a ring word occupies the same slot three issues earlier. -/
private theorem previous_ring {r : Nat} (hr : r/3 = m+1) (base : Nat) :
    Site.ring base (r-3) = Site.ring base r ∧ (r-3)/3 = m := by
  have hm : (r-3)%3 = r%3 := by omega
  exact ⟨by simp [Site.ring, hm], by omega⟩

private theorem ring_copy_seats (r : Nat) : (Word.mb (Site.ring 32 r)).mode.slots = 3 := by
  have hlo : 32 ≤ Site.ring 32 r := by unfold Site.ring; omega
  have hhi : Site.ring 32 r < 56 := by unfold Site.ring; omega
  simp [Word.mode, Mode.slots, hlo, hhi]

private theorem ring_release_seats (r : Nat) : (Word.mb (Site.ring 56 r)).mode.slots = 1 := by
  have hlo : 56 ≤ Site.ring 56 r := by unfold Site.ring; omega
  have hhi : Site.ring 56 r < 80 := by unfold Site.ring; omega
  simp [Word.mode, Word.count, Mode.slots, show ¬Site.ring 56 r < 16 by omega,
    show ¬Site.ring 56 r < 56 by omega, show Site.ring 56 r < 96 by omega]

private theorem copy_for_mma {r : Nat} (hk : 0 < k) (hi : i+1 ≤ n) (hh : h ≤ k)
    (ht : t/32 = 12) (hr : r/2 < (i+1)*k) (hr' : r/2 ≤ i*k+h) (hm : r/3 = m)
    (hj : j < (Word.mb (Site.ring 32 r)).mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb (Site.ring 32 r),m,j) := by
  rw [← hm]
  have hn := Nat.mul_le_mul_right k hi
  have hq : (r/2)/k ≤ i := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr hr)
  obtain ⟨_, hs, hd⟩ := ring_sender_indices hk (show r/2 < n*k by omega)
  rw [ring_copy_seats] at hj
  apply ring_copy hk (by omega) hj
  intro pc'
  apply earlier_tile hi hq
  intro he
  rw [he] at hd
  simp [tileTime, ht, Nat.min_eq_left hh, Nat.min_eq_left (Nat.le_of_lt hs)]
  omega

private theorem previous_for_loader {r base : Nat} (hk : 0 < k) (hi : i+1 ≤ n) (hh : h < k)
    (ht : t/32 = 14) (hr : r/2 = i*k+h) (hm : r/3 = m+1)
    (hb : base = 32 ∨ base = 56) (hj : j < (Word.mb (Site.ring base r)).mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb (Site.ring base r),m,j) := by
  have hn := index_lt hi hh
  have hprev : (r-3)/2 + (r-3)%2 < i*k+h := by omega
  have hlimit : (r-3)/2 < n*k := by omega
  obtain ⟨_, hs, hd⟩ := ring_sender_indices hk hlimit
  have earlier (warp offset pc' : Nat) (hw : warp = 12 ∨ warp = 14) (ho : offset ≤ (r-3)%2) :
      Earlier n k warp ⟨((r-3)/2)/k+1,((r-3)/2)%k+offset,pc'⟩ 0
        (t/32) ⟨i+1,h,pc⟩ (waitStage s) := by
    have hindex : ((r-3)/2)/k*k+(((r-3)/2)%k+offset) < i*k+h := by omega
    have hor := index_order (Nat.le_of_lt hh) hindex
    apply earlier_tile hi (by omega)
    intro he
    have hinner : ((r-3)/2)%k+offset < h := by omega
    rcases hw with rfl | rfl <;>
      simp [tileTime, ht, Nat.min_eq_left (Nat.le_of_lt hh),
        Nat.min_eq_left (show ((r-3)/2)%k+offset ≤ k by omega)] <;> omega
  rcases hb with rfl | rfl
  · rw [ring_copy_seats] at hj
    obtain ⟨hword,hphase⟩ := previous_ring hm 32
    simpa only [hword,hphase,Nat.add_zero] using
      (ring_copy hk hlimit hj (n := n) (t := t) (p := ⟨i+1,h,pc⟩) (s := s)
        (r := r-3) (fun pc' => by simpa using earlier 14 0 pc' (.inr rfl) (by omega)))
  rw [ring_release_seats] at hj
  obtain ⟨hword,hphase⟩ := previous_ring hm 56
  simpa only [hword,hphase] using
    (ring_release hk hlimit (show j = 0 by omega) (n := n) (t := t) (p := ⟨i+1,h,pc⟩)
      (s := s) (r := r-3) (fun pc' => earlier 12 ((r-3)%2) pc' (.inl rfl) (le_refl _)))

private theorem release_for_drain {r : Nat} (hk : 0 < k) (hr : r < 2*(n*k)+3) (hm : r/3 = m+1)
    (hj : j < (Word.mb (Site.ring 56 r)).mode.slots) :
    Supplied(n,k,t,(⟨n+1,0,pc⟩ : Point),s,.mb (Site.ring 56 r),m,j) := by
  have hlimit : (r-3)/2 < n*k := by omega
  obtain ⟨hi,_,_⟩ := ring_sender_indices hk hlimit
  rw [ring_release_seats] at hj
  obtain ⟨hword,hphase⟩ := previous_ring hm 56
  simpa only [hword,hphase] using
    (ring_release hk hlimit (show j = 0 by omega) (n := n) (t := t) (p := ⟨n+1,0,pc⟩)
      (s := s) (r := r-3) (fun _ => earlier_drain hi))

local macro "send_from_slot" : tactic =>
  `(tactic| (
    first
    | (apply elect_supply (by omega); intro u hu)
    | (apply lane_supply (by omega); intro win)
    refine ⟨?_, ?_, ?_, ?_⟩
    rotate_left
    · check_site
    · simp [Site.sends] <;> omega
    ))

private theorem transfer_tile (hb : b = 0 ∨ b = 8) (hm : m+1 ≤ n) (hj : j < 3)
    (he : ∀ pc', Earlier n k 14 ⟨m+1,0,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb b,m,j) := by
  rcases hb with rfl | rfl
  all_goals
    simp only [slot, Nat.reduceEqDiff, ite_true, ite_false, ite_eq_right (show m ≠ n by omega)]
    split_ifs <;> send_from_slot <;> exact he _

private theorem commit_tile (hb : b = 16 ∨ b = 24 ∨ b = 144 ∨ b = 152) (hm : m+1 ≤ n)
    (hj : j = 0) (he : ∀ pc', Earlier n k 12 ⟨m+1,k,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb b,m,j) := by
  subst j
  rcases hb with rfl | rfl | rfl | rfl <;> send_from_slot <;> exact he _

private theorem correction_tail (hb : b = 208 ∨ b = 216) (hm : m+1 ≤ n) (hj : j < 128)
    (he : ∀ pc', Earlier n k ((256+j)/32) ⟨m+1,k,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb b,m,j) := by
  rcases hb with rfl | rfl <;> send_from_slot <;> exact he _

private theorem epilogue_tile (hb : b = 224 ∨ b = 232) (hm : m+1 ≤ n) (hj : j < 32)
    (he : ∀ pc', Earlier n k 13 ⟨m+1,0,pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb b,m,j) := by
  rcases hb with rfl | rfl <;>
    (send_from_slot
     rw [show (416+j)/32 = 13 by omega]
     exact he _)

private theorem previous_index (hk : 0 < k) (hi : 0 < i) :
    i*k-1 = (i-1)*k+(k-1) := by
  have hm := Nat.succ_mul (i-1) k
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ i)] at hm
  omega

private theorem scores_for_softmax (hi : i+1 ≤ n) (hh : h < k) (ht : t < 256)
    (hj : j < (Word.mb (80+8*(t/128))).mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb (80+8*(t/128)),i*k+h,j) := by
  have hg : t/128 = 0 ∨ t/128 = 1 := by omega
  have hr : ∀ pc', tileTime k 12 h pc' < tileTime k (t/32) h pc := by
    intro pc'
    simp only [tileTime]
    split_ifs <;> omega
  rcases hg with hg | hg <;>
    (rw [hg] at hj ⊢
     have hj' : j = 0 := by simpa [Word.mode, Word.count, Mode.slots, Nat.lt_one_iff] using hj
     subst j
     simp [-Bool.forall_bool, slot, sumSlot, quotient i hh, remainder i hh]
     split_ifs <;> send_from_slot <;> exact earlier_tile hi (le_refl i) (fun _ => hr _))

private theorem softmax_sum_for_mma (hb : b = 96 ∨ b = 104 ∨ b = 112 ∨ b = 120)
    (hi : i+1 ≤ n) (hh : 0 < h) (hh' : h ≤ k) (ht : t/32 = 12) (hm : m+1 = i*k+h)
    (hj : if b < 112 then j < 128 else j < 4) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb b,m,j) := by
  have hs : h-1 < k := by omega
  have hm' : m = i*k+(h-1) := by omega
  have hq : m/k = i := by rw [hm', quotient i hs]
  have hr : m%k = h-1 := by rw [hm', remainder i hs]
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp at hj
    simp [-Bool.forall_bool, slot, sumSlot, hq, hr, hj]
    split_ifs <;> send_from_slot <;> apply earlier_tile hi (le_refl i)
    all_goals
      intro _
      simp only [tileTime, ht]
      split_ifs <;> omega

private theorem correction_sum_for_mma (hb : b = 96 ∨ b = 104) (hk : 0 < k)
    (hi : i+1 ≤ n) (hh : 0 < h) (hh' : h ≤ k) (ht : t/32 = 12) (hm : m+1 = i*k+h)
    (hj : j < 256) (hs : 128 ≤ j) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb b,m,j) := by
  have hj' : ¬j < 128 := by omega
  by_cases hm₀ : m = 0
  · rcases hb with rfl | rfl <;>
      simp [-Bool.forall_bool, slot, sumSlot, hj', hm₀] <;> send_from_slot <;> exact earlier_entry hi
  obtain ⟨a,c,hac,hc,hm',hprev⟩ :
      ∃ a c, a ≤ i ∧ c < k ∧ m-1 = a*k+c ∧ (a = i → c+1 < h) := by
    by_cases hh₀ : h = 1
    · have hmi : m = i*k := by omega
      have hi₀ : 0 < i := by
        by_contra hn
        have : i = 0 := by omega
        simp [this, hm₀] at hmi
      exact ⟨i-1,k-1,by omega,by omega,by rw [hmi, previous_index hk hi₀],by omega⟩
    exact ⟨i,h-2,le_refl _,by omega,by omega,by omega⟩
  have hq : (m-1)/k = a := by rw [hm', quotient a hc]
  have hr : (m-1)%k = c := by rw [hm', remainder a hc]
  have hsend : a*k+(c+1) = m := by omega
  rcases hb with rfl | rfl <;> simp [-Bool.forall_bool, slot, sumSlot, hj', hm₀, hq, hr]
  all_goals
    split_ifs <;> send_from_slot <;> apply earlier_tile hi hac
    all_goals
      intro he
      have := hprev he
      simp only [tileTime, ht]
      split_ifs <;> omega

private theorem sums_for_mma (hb : b = 96 ∨ b = 104 ∨ b = 112 ∨ b = 120)
    (hk : 0 < k) (hi : i+1 ≤ n) (hh : 0 < h) (hh' : h ≤ k) (ht : t/32 = 12)
    (hm : m+1 = i*k+h) (hj : j < (Word.mb b).mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb b,m,j) := by
  rcases hb with rfl | rfl | rfl | rfl
  all_goals simp [Word.mode, Word.count, Mode.slots] at hj
  all_goals first
    | exact softmax_sum_for_mma (by simp) hi hh hh' ht hm (by simpa using hj)
    | by_cases hs : j < 128
      · exact softmax_sum_for_mma (by simp) hi hh hh' ht hm (by simpa using hs)
      · exact correction_sum_for_mma (by simp) hk hi hh hh' ht hm hj (by omega)

/-- Word 200 can be supplied in the next round, before correction reaches its pivot. -/
private theorem correction_supply {g : Nat}
    (hg : g < 2) (hi : i+1 ≤ n) (hh : h ≤ k) (hj : j < 128)
    (he : ∀ h' pc', tileTime k ((256+j)/32) h' pc' ≤
        (if g = 1 ∧ h < k then 8*(h+1)+3 else 8*h+5) →
        Earlier n k ((256+j)/32) ⟨i+1,h',pc'⟩ 0 (t/32) p (waitStage s)) :
    Supplied(n,k,t,p,s,.mb (192+8*g),i*(k+1)+h,j) := by
  have hg' : g = 0 ∨ g = 1 := by omega
  have hh' : h < k+1 := by omega
  rcases hg' with rfl | rfl <;> simp [-Bool.forall_bool, slot, corrSlot, quotient i hh', remainder i hh']
  all_goals
    split_ifs <;> send_from_slot <;> apply he
    all_goals
      have hw₀ : ¬(256+j)/32 < 4 := by omega
      have hw₁ : ¬(256+j)/32 < 8 := by omega
      have hw₂ : (256+j)/32 < 12 := by omega
      simp (disch := omega) [tileTime, hw₀, hw₁, hw₂, ite_eq_left, ite_eq_right]
      try split_ifs
      all_goals omega

private theorem correction_for_softmax (hi : i+1 ≤ n) (hh : h < k) (ht : t < 256)
    (hpc : pc = (if h = 0 then 2397 else 3309)) (hj : j < 128) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,.mb (192+8*(t/128)),i*(k+1)+h,j) := by
  apply correction_supply (by omega) hi (Nat.le_of_lt hh) hj
  intro h' pc' hs
  apply earlier_tile hi (le_refl i)
  intro _
  have hl : (if h = 0 then 2397 ≤ pc else 3309 ≤ pc) := by
    rw [hpc]
    split_ifs <;> decide
  by_cases hw : t/32 < 4
  · have hg : t/128 ≠ 1 := by omega
    simp [hg] at hs
    conv_rhs => simp only [tileTime, hw, ite_true, hh, hl, and_self, Nat.min_eq_left (Nat.le_of_lt hh)]
    omega
  have hg : t/128 = 1 := by omega
  have hw' : t/32 < 8 := by omega
  simp [hg, hh] at hs
  conv_rhs => simp only [tileTime, hw, hw', ite_true, ite_false, hl, Nat.min_eq_left (show h+1 ≤ k by omega)]
  omega

private theorem named_tile {g : Nat} (hg : g < 2) (hi : i+1 ≤ n) (hh : h ≤ k)
    (ht₀ : 256 ≤ t) (ht₁ : t < 384) (hj : j < 64)
    (hpc : pc = (if g = 0 then (if h = 0 then 3556 else if h < k then 3562 else 4031)
      else (if h = 0 then 3559 else if h < k then 3787 else 4391))) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),
      .bar (3+4*g+t/32%4) 64 true (i*(k+1)+h) (32+t%32),
      .bar (3+4*g+t/32%4),i*(k+1)+h,j) := by
  let id := 3+4*g+t/32%4
  have hid₀ : id ≠ 0 := by dsimp [id]; omega
  have hid₂ : id ≠ 2 := by dsimp [id]; omega
  have hid : id < 7 ↔ g = 0 := by dsimp [id]; omega
  have hw : (id-3)%4 = t/32%4 := by dsimp [id]; omega
  have hh' : h < k+1 := by omega
  change Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),.bar id 64 true (i*(k+1)+h) (32+t%32),
    .bar id,i*(k+1)+h,j)
  simp only [slot, namedSlot, ite_eq_right hid₀, ite_eq_right hid₂, quotient i hh', remainder i hh']
  by_cases hs : j < 32
  · simp only [hs, ite_true]
    split_ifs at hpc ⊢ <;> subst pc <;> send_from_slot
    all_goals
      apply earlier_tile hi (le_refl i)
      intro _
      simp only [tileTime]
      dsimp [id]
      split_ifs <;> omega
  have hw' : (256+32*((id-3)%4)+(j-32))/32 = t/32 := by
    rw [hw]
    omega
  simp only [hs, ite_false, hid]
  split_ifs at hpc ⊢ <;> subst pc <;> send_from_slot
  all_goals
    rw [hw']
    apply Earlier.local_lt
    exact .inr ⟨rfl, by change 2 < 3; decide⟩

private theorem entry_supplies (ht : t < 512) (hl : Site.entry t wins pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨0,0,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.entry, ht, ite_true] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals have hm₀ : m = 0 := by omega
  all_goals subst m
  all_goals first
    | exact entry_zero (by simpa [Word.mode, Mode.slots] using hj)
    | exact entry_two (by split_ifs <;> omega) (by simpa [Word.mode, Mode.slots] using hj)

private theorem drain_supplies (hk : 0 < k) (hl : Site.drain n k t wins pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨n+1,0,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.drain] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals first
    | exact release_for_drain hk (by omega) hm hj
    | apply commit_tile (by decide) (by omega) (by simpa [Word.mode, Word.count, Mode.slots, Nat.lt_one_iff] using hj)
      intro pc'
      exact earlier_drain (by omega)
    | apply epilogue_tile (by decide) (by omega) (by simpa [Word.mode, Word.count, Mode.slots] using hj)
      intro pc'
      exact earlier_drain (by omega)
    | have hm₁ : m = 1 := by omega
      subst m
      exact drain_two (by assumption) (by simpa [Word.mode, Mode.slots] using hj)
    | have hn : 0 < n := by
        by_contra hn
        have : n = 0 := by omega
        simp [this] at hm
      have hd := previous_index (k := k+1) (by omega) hn
      have he : m = (n-1)*(k+1)+k := by omega
      have hg : t/128 = 0 ∨ t/128 = 1 := by omega
      have hj' : j < 128 := by rcases hg with hg | hg <;> simpa [hg, Word.mode, Word.count, Mode.slots] using hj
      rw [he]
      apply correction_supply (g := t/128) (i := n-1) (h := k) (by omega) (by omega) (le_refl k) hj'
      intro h' pc' _
      exact earlier_drain (by omega)

private theorem loader_supplies (hk : 0 < k) (hi : i+1 ≤ n) (ht : t/32 = 14)
    (hh : Site.stage k h pc 428 509) (hl : Site.loader k i h wins pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.loader] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals have hkey : h < k := by unfold Site.stage at hh; split_ifs at hh <;> omega
  all_goals first
    | exact previous_for_loader hk hi hkey ht (by omega) hm (by decide) hj
    | apply transfer_tile (by decide) (by omega) (by simpa [Word.mode, Mode.slots] using hj)
      intro pc'
      exact earlier_tile hi (by omega) (by omega)
    | apply commit_tile (by decide) (by omega) (by simpa [Word.mode, Word.count, Mode.slots, Nat.lt_one_iff] using hj)
      intro pc'
      exact earlier_tile hi (by omega) (by omega)

private theorem mma_supplies (hk : 0 < k) (hi : i+1 ≤ n) (ht : t/32 = 12)
    (hh : Site.stage k h pc 753 989) (hl : Site.mma k i h wins pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.mma] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals unfold Site.stage at hh
  all_goals simp at hh
  all_goals have hle : h ≤ k := by omega
  all_goals first
    | apply transfer_tile (by decide) (by omega) (by simpa [Word.mode, Mode.slots] using hj)
      intro pc'
      apply earlier_tile hi (by omega)
      intro _
      simp [tileTime, ht]
    | refine sums_for_mma ?_ hk hi ?_ hle ht ?_ hj
      · decide
      · omega
      · omega
    | have hmul : (i+1)*k = i*k+k := Nat.succ_mul i k
      refine copy_for_mma hk hi hle ht ?_ ?_ ?_ hj <;> omega

private theorem softmax_supplies (hk : 0 < k) (hi : i+1 ≤ n) (ht : t < 256)
    (hh : Site.stage k h pc 2531 3449) (hl : Site.softmax k i h t wins pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.softmax] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals unfold Site.stage at hh
  all_goals simp at hh
  all_goals first
    | have he : m = i*k+h := by omega
      rw [he]
      exact scores_for_softmax hi (by omega) ht hj
    | have he : m = i*(k+1)+h := by omega
      have hg : t/128 = 0 ∨ t/128 = 1 := by omega
      have hj' : j < 128 := by rcases hg with hg | hg <;> simpa [hg, Word.mode, Word.count, Mode.slots] using hj
      rw [he]
      exact correction_for_softmax hi (by omega) ht (by split_ifs <;> omega) hj'
    | have hi₀ : 0 < i := by
        by_contra hn
        have : i = 0 := by omega
        simp [this, show h = 0 by omega] at hm
      have hd := previous_index (k := k+1) (by omega) hi₀
      have he : m = (i-1)*(k+1)+k := by omega
      have hg : t/128 = 0 ∨ t/128 = 1 := by omega
      have hj' : j < 128 := by rcases hg with hg | hg <;> simpa [hg, Word.mode, Word.count, Mode.slots] using hj
      rw [he]
      apply correction_supply (g := t/128) (i := i-1) (h := k) (by omega) (by omega) (le_refl k) hj'
      intro h' pc' _
      exact earlier_tile hi (by omega) (by omega)

private theorem correction_supplies (hk : 0 < k) (hi : i+1 ≤ n) (ht₀ : 256 ≤ t) (ht₁ : t < 384)
    (hh : Site.stage k h pc 3562 4019) (hl : Site.correction k i h t pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨i+1,h,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.correction] at hl
  split at hl <;> cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals unfold Site.stage at hh
  all_goals simp at hh
  all_goals first
    | have he : m = i*(k+1)+h := by omega
      rw [he]
      have hj' : j < 64 := by
        simpa (disch := omega) [Word.mode, Mode.slots, ite_eq_right] using hj
      first
      | refine named_tile (g := 0) (by decide) hi (by omega) ht₀ ht₁ hj' ?_
        split_ifs <;> omega
      | refine named_tile (g := 1) (by decide) hi (by omega) ht₀ ht₁ hj' ?_
        simp only [Nat.reduceEqDiff, ite_false]
        split_ifs
        all_goals omega
    | refine commit_tile ?_ (by omega) ?_ ?_
      · decide
      · simpa [Word.mode, Word.count, Mode.slots, Nat.lt_one_iff] using hj
      · intro pc'
        apply earlier_tile hi (by omega)
        intro _
        simp only [tileTime, Nat.min_self]
        split_ifs <;> omega
    | apply epilogue_tile (by decide) (by omega) (by simpa [Word.mode, Word.count, Mode.slots] using hj)
      intro pc'
      exact earlier_tile hi (by omega) (by omega)

private theorem epilogue_supplies (hi : i+1 ≤ n) (ht : t/32 = 13)
    (hl : Site.epilogue i t pc = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    Supplied(n,k,t,(⟨i+1,0,pc⟩ : Point),s,w,m,j) := by
  simp only [Site.epilogue] at hl
  split at hl <;> cases hl
  all_goals simp [Site.returns] at hs
  all_goals obtain ⟨rfl,hm⟩ := hs
  all_goals
    have hj' : j < 128 := by simpa [Word.mode, Word.count, Mode.slots] using hj
    apply correction_tail (by decide) (by omega) hj'
    intro pc'
    apply earlier_tile hi (by omega)
    intro _
    simp only [tileTime, ht, Nat.min_self]
    split_ifs <;> omega

/-- Each seat in the required phase has a contributor whose arrival (or
issue) ranks earlier than the return. The contributor can be a fixed
thread or the elected lane of a particular warp. -/
theorem supplies {n k t m j : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}
    (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    ∃ x : Slot, x.Valid ∧ ∀ u win p', x.Fits u win p' →
      ∃ s', siteAt n k u win p' = some s' ∧ s'.sends = some (w,m,j) ∧
        Earlier n k (u/32) p' (arriveStage s') (t/32) p (waitStage s) := by
  refine ⟨slot n k w m j, ?_⟩
  rcases p with ⟨o,h,pc⟩
  by_cases ho : o = 0
  · subst o
    by_cases hh : h = 0
    · subst h
      exact entry_supplies ht (by simpa [siteAt] using hl) hs hj
    · simp [siteAt, hh] at hl
  by_cases hn : o ≤ n
  · obtain ⟨i,rfl⟩ : ∃ i, o = i+1 := ⟨o-1,by omega⟩
    simp only [siteAt, Nat.add_one_ne_zero, ite_false, ite_eq_left hn, Nat.add_sub_cancel, Site.tile] at hl
    split_ifs at hl <;> first
      | exact softmax_supplies hk hn (by assumption) (by assumption) hl hs hj
      | exact correction_supplies hk hn (by omega) (by assumption) (by assumption) hl hs hj
      | exact mma_supplies hk hn (by omega) (by assumption) hl hs hj
      | subst h; exact epilogue_supplies hn (by omega) hl hs hj
      | exact loader_supplies hk hn (by omega) (by assumption) hl hs hj
  by_cases hd : o = n+1 ∧ h = 0
  · obtain ⟨rfl,rfl⟩ := hd
    exact drain_supplies hk (by simpa [siteAt, hn] using hl) hs hj
  · simp [siteAt, ho, hn, hd] at hl

end Lachesis.FA4.Protocol
