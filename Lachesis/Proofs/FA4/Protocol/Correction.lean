import Proofs.FA4.Protocol.Chain

/-!
# Correction and softmax exchange

A correction arrival needs its warp's named return. That return needs the
softmax seats whose preceding waits make the phase safe to reuse. For a
pending wait we choose the seat of its own softmax lane.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Exec.Protocol

variable {n k i j g b id t m seat : Nat} {wins : Bool} {p : Point} {s : Site}

private theorem coordinates (k v : Nat) : ∃ i j, v = i*(k+1)+j ∧ j ≤ k :=
  ⟨v/(k+1), v%(k+1), by simpa [Nat.mul_comm] using (Nat.div_add_mod v (k+1)).symm,
    Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))⟩

private theorem round_lt {i' j' : Nat} (hj : j ≤ k) (hj' : j' ≤ k)
    (h : i'*(k+1)+j' < i*(k+1)+j) :
    i' < i ∨ i' = i ∧ j' < j := by
  have hb : (i'*(k+1)+j')/(k+1) ≤ (i*(k+1)+j)/(k+1) := Nat.div_le_div_right h.le
  rw [quotient i' (Nat.lt_succ_of_le hj'), quotient i (Nat.lt_succ_of_le hj)] at hb
  rcases hb.lt_or_eq with hlt | rfl
  · exact .inl hlt
  exact .inr ⟨rfl,by omega⟩

private theorem named_seats (hid : 3 ≤ id) : (Word.bar id).mode.slots = 64 := by
  simp [Word.mode, Mode.slots, show id ≠ 0 by omega, show id ≠ 2 by omega]

private theorem correction_seats (hg : g < 2) : (Word.mb (192+8*g)).mode.slots = 128 := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> rfl

private theorem named_slot (hid : 3 ≤ id) (hj : j ≤ k) :
    slot n k (.bar id) (i*(k+1)+j) seat =
      if seat < 32 then
        .lane (32*(id-3)+seat) ⟨i+1,j,if j = 0 then 1764 else if j < k then 2742 else 3451⟩
      else
        .lane (256+32*((id-3)%4)+(seat-32))
          ⟨i+1,j,if id < 7 then (if j = 0 then 3556 else if j < k then 3562 else 4031)
            else (if j = 0 then 3559 else if j < k then 3787 else 4391)⟩ := by
  have hj' : j < k+1 := by omega
  simp [slot, namedSlot, quotient i hj', remainder i hj',
    show id ≠ 0 by omega, show id ≠ 2 by omega]

private theorem correction_slot (hg : g < 2) (hj : j ≤ k) :
    slot n k (.mb (192+8*g)) (i*(k+1)+j) seat =
      .lane (256+seat)
        (if g = 0 then ⟨i+1,j,if j = 0 then 3558 else if j < k then 4015 else 4034⟩
        else if j < k then ⟨i+1,j+1,if j+1 < k then 3786 else 4030⟩
        else ⟨i+1,j,4394⟩) := by
  have hj' : j < k+1 := by omega
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;>
    simp [slot, corrSlot, quotient i hj', remainder i hj']

private theorem tile_site (hi : i < n) {pc : Nat} :
    siteAt n k t wins ⟨i+1,j,pc⟩ = Site.tile k i j t wins pc := by
  simp [siteAt, hi]

private theorem named_return (hi : i < n) (hj : j ≤ k)
    (hid : 3 ≤ id ∧ id < 11) (hs : 32 ≤ seat ∧ seat < 64)
    (ht : t = 256+32*((id-3)%4)+(seat-32)) :
    ∃ q, (slot n k (.bar id) (i*(k+1)+j) seat).Fits t wins q ∧
      siteAt n k t wins q = some (.bar id 64 true (i*(k+1)+j) seat) := by
  rw [named_slot hid.1 hj, ite_eq_right (by omega : ¬seat < 32)]
  refine ⟨_,⟨ht,rfl⟩,?_⟩
  subst t
  rw [tile_site hi]
  have htlo : ¬256+32*((id-3)%4)+(seat-32) < 256 := by omega
  have hthi : 256+32*((id-3)%4)+(seat-32) < 384 := by omega
  simp only [Site.tile, htlo, hthi, ite_false, ite_true]
  have hseat : 32+(256+32*((id-3)%4)+(seat-32))%32 = seat := by omega
  have hlo : id < 7 → 3+(256+32*((id-3)%4)+(seat-32))/32%4 = id := by omega
  have hhi : ¬id < 7 → 7+(256+32*((id-3)%4)+(seat-32))/32%4 = id := by omega
  by_cases hw : id < 7
  all_goals
    by_cases hz : j = 0
    · subst j
      simp [Site.stage, Site.correction, *]
    by_cases ht : j < k
    · have hp : 0 < j := by omega
      simp [Site.stage, Site.correction, *]
    · have he : j = k := by omega
      subst j
      have hn : k ≠ 0 := by omega
      simp [Site.stage, Site.correction, *]

/-- Each correction arrival needs the named return in its own warp. -/
private theorem correction_before_named (hi : i < n) (hj : j ≤ k)
    (hg : g < 2) (hs : seat < 128) :
    BeforeSlot n k (.bar (3+4*g+seat/32)) (i*(k+1)+j+1)
      (slot n k (.mb (192+8*g)) (i*(k+1)+j) seat) := by
  intro t wins p hf
  have hid : 3 ≤ 3+4*g+seat/32 ∧ 3+4*g+seat/32 < 11 := by omega
  have hra : 32 ≤ 32+seat%32 ∧ 32+seat%32 < 64 := by omega
  rw [correction_slot hg hj] at hf
  have ht : t = 256+seat := hf.1
  obtain ⟨q,hq,hl⟩ := named_return (wins := wins) hi hj hid hra (by omega : t = _)
  refine ⟨q,_,?_,hl,rfl⟩
  rw [named_slot hid.1 hj, ite_eq_right (by omega : ¬32+seat%32 < 32)] at hq
  rw [hf.2,hq.2]
  change Point.Lt _ _
  have hgroup : (3+4*g+seat/32 < 7) ↔ g = 0 := by omega
  simp only [hgroup]
  by_cases hz : g = 0
  · by_cases hj0 : j = 0 <;> by_cases hjk : j < k <;>
      simp [Point.Lt, hz, hj0, hjk]
  by_cases hjk : j < k
  · simp only [hz, hjk, ite_false, ite_true]
    exact .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩
  simp only [hz, hjk, ite_false]
  by_cases hj0 : j = 0 <;> simp [Point.Lt, hj0]

/-- Every softmax named arrival follows its wait on the matching correction phase. -/
private theorem softmax_before_correction (hi : i < n) (hj : j ≤ k)
    (hid : 3 ≤ id ∧ id < 11) (hs : seat < 32) :
    BeforeSlot n k (.mb (192+8*((id-3)/4))) (i*(k+1)+j)
      (slot n k (.bar id) (i*(k+1)+j) seat) := by
  intro t wins p hf
  rw [named_slot hid.1 hj, ite_eq_left hs] at hf
  obtain ⟨rfl,rfl⟩ := hf
  have ht : 32*(id-3)+seat < 256 := by omega
  have hd : (32*(id-3)+seat)/128 = (id-3)/4 := by omega
  by_cases hz : j = 0
  · subst j
    refine ⟨⟨i+1,0,1175⟩,.wait _ _,?_,?_,rfl⟩
    · change Point.Lt _ _
      simp [Point.Lt]
    simp [tile_site hi, Site.tile, Site.stage, Site.softmax, ht, hd]
  · have hv : i*(k+1)+(j-1)+1 = i*(k+1)+j := by omega
    refine ⟨⟨i+1,j-1,if j = 1 then 2397 else 3309⟩,.wait _ _,?_,?_,rfl⟩
    · exact .inr ⟨rfl,.inl (show j-1 < j by omega)⟩
    by_cases ho : j = 1
    · subst j
      simp [tile_site hi, Site.tile, Site.stage, Site.softmax, ht, hd]
    · simp [tile_site hi, Site.tile, Site.stage, Site.softmax, ht, hd, ho, hv,
        show 0 < j-1 by omega, show j-1 < k by omega]

private theorem exchange_send {w : Word} (hl : siteAt n k t wins p = some s)
    (hs : s.sends = some (w,m,seat)) :
    match w with
    | .bar id => 3 ≤ id → p.outer ≤ n ∧ id < 11
    | .mb b => 160 ≤ b ∧ b < 208 → p.outer ≤ n ∧ (b = 192 ∨ b = 200) := by
  simp only [siteAt, Site.tile] at hl
  split_ifs at hl
  all_goals
    simp only [Site.entry, Site.drain, Site.softmax, Site.correction, Site.mma, Site.epilogue,
      Site.loader] at hl
    split at hl <;> (try split at hl) <;> cases hl
  all_goals
    simp only [Site.sends, Option.some.injEq, Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl,rfl,rfl⟩ := hs
  all_goals
    intro hb
    first | omega | (unfold Site.ring at hb; omega)

private theorem correction_outer (hg : g < 2) (hj : j ≤ k)
    (hf : (slot n k (.mb (192+8*g)) (i*(k+1)+j) seat).Fits t wins p) :
    p.outer = i+1 := by
  rw [correction_slot hg hj] at hf
  have he := congrArg Point.outer hf.2
  split_ifs at he <;> exact he

private theorem named_outer (hid : 3 ≤ id) (hj : j ≤ k)
    (hf : (slot n k (.bar id) (i*(k+1)+j) seat).Fits t wins p) :
    p.outer = i+1 := by
  rw [named_slot hid hj] at hf
  split at hf <;> exact congrArg Point.outer hf.2

private theorem reuse_named (hi : i < n) (hj : j ≤ k)
    (hid : 3 ≤ id ∧ id < 11) (hs : seat < 64) (hm : m+1 = i*(k+1)+j) :
    Reuse n k (.bar id) (m+1) seat := by
  obtain ⟨i',j',hp,hj'⟩ := coordinates k m
  have hl : i'*(k+1)+j' < i*(k+1)+j := by omega
  have hlt := round_lt hj hj' hl
  have hi' : i' < n := by omega
  rw [Reuse, hm]
  by_cases hsoft : seat < 32
  · let g := (id-3)/4
    let a := 32*((id-3)%4)
    have hg : g < 2 := by dsimp [g]; omega
    have ha : a < 128 := by dsimp [a]; omega
    refine .via (softmax_before_correction hi hj hid hsoft) hl
      (by rwa [correction_seats hg]) (.here ?_)
    have hid' : 3+4*g+a/32 = id := by dsimp [g,a]; omega
    simpa only [hid', ← hp, hm] using correction_before_named hi' hj' hg ha
  apply Chain.here
  intro t wins p hf
  rw [named_slot hid.1 hj, ite_eq_right hsoft] at hf
  obtain ⟨q,hq,hr⟩ := named_return (wins := wins) hi' hj' hid ⟨by omega,hs⟩ hf.1
  refine ⟨q,_,?_,hr,?_⟩
  · rw [named_slot hid.1 hj', ite_eq_right hsoft] at hq
    rw [hf.2,hq.2]
    rcases hlt with hlt | ⟨he,hlt⟩
    · exact .inl (Nat.add_lt_add_right hlt 1)
    · exact .inr ⟨congrArg (·+1) he,.inl hlt⟩
  · simp only [Site.returns, ← hp, hm]

private theorem reuse_correction (hi : i < n) (hj : j ≤ k)
    (hg : g < 2) (hs : seat < 128) :
    Reuse n k (.mb (192+8*g)) (i*(k+1)+j) seat := by
  have hid : 3 ≤ 3+4*g+seat/32 ∧ 3+4*g+seat/32 < 11 := by omega
  refine .via (correction_before_named hi hj hg hs) (Nat.lt_succ_self _)
    (by rw [named_seats hid.1]; decide : 0 < (Word.bar (3+4*g+seat/32)).mode.slots) (.here ?_)
  have hg' : (3+4*g+seat/32-3)/4 = g := by omega
  simpa only [hg'] using softmax_before_correction hi hj hid (by decide : 0 < 32)

private theorem protect_softmax_round (hi : i < n) (hj : j ≤ k) (ht : t < 256)
    (hguard : Guards t p (slot n k (.bar (3+t/32)) (i*(k+1)+j) (t%32))) :
    Protected n k t p (.mb (192+8*(t/128))) (i*(k+1)+j) := by
  let g := t/128
  let a := 32*(t/32%4)
  have hg : g < 2 := by dsimp [g]; omega
  have ha : a < 128 := by dsimp [a]; omega
  have hid : 3+4*g+a/32 = 3+t/32 := by dsimp [g,a]; omega
  refine ⟨a,by rwa [correction_seats hg],fun _ _ _ _ _ _ => ?_⟩
  refine .via (seat := t%32) (correction_before_named hi hj hg ha) (Nat.lt_succ_self _)
    (by rw [named_seats (by omega)]; omega) (.here ?_)
  change Guards t p (slot n k (.bar (3+4*g+a/32)) _ _)
  rwa [hid]

private theorem protect_softmax {pc : Nat} (hk : 0 < k) (hi : i < n) (ht : t < 256)
    (hj : Site.stage k j pc 2531 3449) (hl : Site.softmax k i j t wins pc = some s)
    (hb : 160 ≤ b ∧ b < 208) (hr : s.returns = some (.mb b,m)) :
    Protected n k t ⟨i+1,j,pc⟩ (.mb b) m := by
  simp only [Site.softmax] at hl
  split at hl <;> (try split at hl) <;> cases hl
  all_goals
    simp only [Site.returns, Option.some.injEq, Prod.mk.injEq, Word.mb.injEq] at hr
  all_goals obtain ⟨rfl,rfl⟩ := hr
  all_goals try (exfalso; omega)
  all_goals simp [Site.stage] at hj
  · subst j
    apply protect_softmax_round hi (Nat.zero_le k) ht
    rw [named_slot (by omega) (Nat.zero_le k), ite_eq_left (Nat.mod_lt _ (by decide : 0 < 32))]
    exact ⟨by omega, .inr ⟨rfl,.inr ⟨rfl,show 1175 < 1764 by decide⟩⟩⟩
  all_goals
    rw [Nat.add_assoc]
    have hj' : j+1 ≤ k := by omega
    apply protect_softmax_round hi hj' ht
    rw [named_slot (by omega) hj', ite_eq_left (Nat.mod_lt _ (by decide : 0 < 32))]
    exact ⟨by omega, .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩⟩

/-- The next correction seat would belong to a tile beyond the last admitted tile. -/
private theorem protect_drain (hk : 0 < k) (hg : g < 2) :
    Protected n k t p (.mb (192+8*g)) (n*(k+1)) := by
  refine ⟨0,by rw [correction_seats hg]; decide,?_⟩
  intro u wins q s hl hs
  have hbound := ((exchange_send hl hs) (by omega)).1
  have hf := (fits hk hl).get hs
  have ho := correction_outer hg (Nat.zero_le k) (by simpa only [Nat.add_zero] using hf)
  omega

private theorem protect_exchange (hk : 0 < k) (hl : siteAt n k t wins p = some s)
    (hb : 160 ≤ b ∧ b < 208) (hr : s.returns = some (.mb b,m)) :
    Protected n k t p (.mb b) m := by
  obtain ⟨_|i,j,pc⟩ := p
  all_goals
    simp only [siteAt, Site.tile, ite_true, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] at hl
    split_ifs at hl
  all_goals try (exact protect_softmax hk (by omega) (by assumption) (by assumption) hl hb hr)
  all_goals
    simp only [Site.entry, Site.drain, Site.correction, Site.mma, Site.epilogue, Site.loader] at hl
    split at hl <;> (try split at hl) <;> cases hl
  all_goals simp [Site.returns] at hr
  all_goals obtain ⟨rfl,rfl⟩ := hr
  all_goals first
    | exact protect_drain hk (by omega)
    | (exfalso; first | omega | (unfold Site.ring at hb; omega))

-- The labelled site already gives the lane bounds needed in the proof.
set_option linter.unusedVariables false in
theorem correction_chains {n k t : Nat} {wins : Bool} {p : Point} {s : Site}
    (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s) :
    (∀ {id m j}, 3 ≤ id → s.sends = some (.bar id,m+1,j) → Reuse n k (.bar id) (m+1) j) ∧
    (∀ {b m j}, 160 ≤ b ∧ b < 208 → s.sends = some (.mb b,m+1,j) → Reuse n k (.mb b) (m+1) j) ∧
    (∀ {b m}, 160 ≤ b ∧ b < 208 → s.returns = some (.mb b,m) → Protected n k t p (.mb b) m) := by
  refine ⟨?_,?_,fun hb hr => protect_exchange hk hl hb hr⟩
  · intro id m seat hid hs
    obtain ⟨ho,hu⟩ := (exchange_send hl hs) hid
    obtain ⟨i,j,hm,hj⟩ := coordinates k (m+1)
    have hf := (fits hk hl).get hs
    rw [hm] at hf
    have he := named_outer hid hj hf
    have hseat := (Site.send_shape (Site.shape hl) hs).2
    rw [named_seats hid] at hseat
    exact reuse_named (by omega) hj ⟨hid,hu⟩ hseat hm
  · intro b m seat hb hs
    obtain ⟨ho,hw⟩ := (exchange_send hl hs) hb
    obtain ⟨g,hg,rfl⟩ : ∃ g, g < 2 ∧ b = 192+8*g := by
      rcases hw with rfl | rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    obtain ⟨i,j,hm,hj⟩ := coordinates k (m+1)
    have hf := (fits hk hl).get hs
    rw [hm] at hf ⊢
    have he := correction_outer hg hj hf
    have hseat := (Site.send_shape (Site.shape hl) hs).2
    rw [correction_seats hg] at hseat
    exact reuse_correction (by omega) hj hg hseat

end Lachesis.FA4.Protocol
