import Proofs.FA4.Protocol.Slot

/-! # A lane's preceding wait on a word -/

namespace Lachesis.FA4.Protocol

variable {n k t i j pc b m : Nat} {wins : Bool} {p : Point}

private theorem earlier_tile (hi : i+1 ≤ n) (hp : (⟨i+1,j,pc⟩ : Point) < p)
    (hw : Site.tile k i j t wins pc = some (.wait b m)) :
    ∃ p', p' < p ∧ siteAt n k t wins p' = some (.wait b m) := by
  exact ⟨⟨i+1,j,pc⟩,hp,by simpa [siteAt,hi] using hw⟩

private theorem earlier_outer {j' pc' : Nat} (hi : 0 < i) (hn : i ≤ n)
    (hw : Site.tile k (i-1) j' t wins pc' = some (.wait b m)) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b m) := by
  exact earlier_tile (p := ⟨i+1,j,pc⟩) (i := i-1) (by omega)
    (.inl (show (i-1)+1 < i+1 by omega)) hw

private theorem earlier_key {i' j' pc' : Nat} (hi : i ≤ n) (hn : i+1 ≤ n ∨ j = 0)
    (hj : j ≤ k) (hkey : i'*k+j' < i*k+j)
    (hw : Site.tile k i' j' t wins pc' = some (.wait b m)) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b m) := by
  by_cases h : i' < i
  · exact earlier_tile (by omega) (.inl (Nat.succ_lt_succ h)) hw
  have he : i' = i := by
    by_contra hne
    have hmul := Nat.mul_le_mul_right k (show i+1 ≤ i' by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  subst i'
  have hinner : j' < j := by omega
  exact earlier_tile (j := j') (by omega) (.inr ⟨rfl,.inl hinner⟩) hw

private theorem pred_mul_add (hi : 0 < i) : (i-1)*k+k = i*k := by
  rw [← Nat.succ_mul, show (i-1).succ = i by omega]

private theorem ring_back (base : Nat) {r : Nat} (hr : 3 ≤ r) :
    Site.ring base (r-3) = Site.ring base r ∧ (r-3)/3+1 = r/3 := by
  have he : (r-3)%3 = r%3 := by omega
  exact ⟨by simp [Site.ring,he],by omega⟩

/-- Both loader halves use the key's peeled or loop position. -/
private theorem loader_ring {r base : Nat} (hk : 0 < k) (ht : 448 ≤ t) (ht' : t < 480)
    (hb : base = 32 ∨ base = 56) :
    ∃ i' j' pc', i'*k+j' = r/2 ∧
      Site.tile k i' j' t wins pc' = some (.wait (Site.ring base r) (r/3)) := by
  let i' := (r/2)/k
  let j' := (r/2)%k
  have hj : j' < k := Nat.mod_lt _ hk
  have hkey : i'*k+j' = r/2 := by
    simpa [i',j',Nat.mul_comm] using Nat.div_add_mod (r/2) k
  have hr : 2*(i'*k+j') + (if r%2 = 0 then 0 else 1) = r := by
    rw [hkey]
    split <;> omega
  refine ⟨i',j',if r%2 = 0 then
    (if j' = 0 then (if base = 32 then 296 else 297) else (if base = 32 then 431 else 432))
    else (if j' = 0 then (if base = 32 then 390 else 391) else (if base = 32 then 471 else 472)),hkey,?_⟩
  simp only [Site.tile, ite_eq_right (show ¬t < 256 by omega), ite_eq_right (show ¬t < 384 by omega),
    ite_eq_right (show ¬t < 416 by omega), ite_eq_right (Nat.not_lt.mpr ht), ite_eq_left ht']
  rcases hb with rfl | rfl <;> by_cases he : r%2 = 0 <;> by_cases hz : j' = 0 <;>
    simp [he,hz] at hr <;> simp [he,hz,Site.stage,Site.loader,hj,Nat.pos_of_ne_zero,hr]

/-- MMA consumes the odd half at the next key position, including the tail. -/
private theorem mma_ring {r : Nat} (hk : 0 < k) (ht : 384 ≤ t) (ht' : t < 416) :
    ∃ i' j' pc', i'*k+j' ≤ r/2+1 ∧
      Site.tile k i' j' t wins pc' = some (.wait (Site.ring 32 r) (r/3+1)) := by
  let i' := (r/2)/k
  let j' := (r/2)%k
  have hj : j' < k := Nat.mod_lt _ hk
  have hkey : i'*k+j' = r/2 := by
    simpa [i',j',Nat.mul_comm] using Nat.div_add_mod (r/2) k
  simp only [Site.tile, ite_eq_right (show ¬t < 256 by omega), ite_eq_right (Nat.not_lt.mpr ht), ite_eq_left ht']
  by_cases he : r%2 = 0
  · have hr : 2*(i'*k+j') = r := by rw [hkey]; omega
    refine ⟨i',j',if j' = 0 then 611 else 810,by omega,?_⟩
    by_cases hz : j' = 0 <;> (try simp [hz] at hr) <;> simp [hz,Site.stage,Site.mma,hj,Nat.pos_of_ne_zero,hr]
  · have hr : 2*(i'*k+(j'+1))-1 = r := by have := hkey; omega
    refine ⟨i',j'+1,if j'+1 < k then 756 else 1000,by omega,?_⟩
    by_cases hj' : j'+1 < k
    · simp [hj',Site.stage,Site.mma,hr]
    · have heq : j'+1 = k := by omega
      simp [Site.stage,Site.mma,heq,show 2*(i'*k+k)-1 = r by omega]

private theorem earlier_loader_ring {r base : Nat} (hk : 0 < k) (ht : 448 ≤ t) (ht' : t < 480)
    (hb : base = 32 ∨ base = 56) (hi : i ≤ n) (hn : i+1 ≤ n ∨ j = 0) (hj : j ≤ k)
    (hr : r ≤ 2*(i*k+j)+2) (hm : r/3 = m+2) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait (Site.ring base r) (m+1)) := by
  obtain ⟨i',j',pc',hkey,hw⟩ := loader_ring (r := r-3) (wins := wins) hk ht ht' hb
  obtain ⟨hb',hm'⟩ := ring_back base (show 3 ≤ r by omega)
  rw [hb',show (r-3)/3 = m+1 by omega] at hw
  exact earlier_key hi hn hj (by omega) hw

private theorem earlier_mma_ring {r : Nat} (hk : 0 < k) (ht : 384 ≤ t) (ht' : t < 416)
    (hi : i+1 ≤ n) (hj : j ≤ k) (hr : r ≤ 2*(i*k+j)) (hm : r/3+1 = m+2) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait (Site.ring 32 r) (m+1)) := by
  obtain ⟨i',j',pc',hkey,hw⟩ := mma_ring (r := r-3) (wins := wins) hk ht ht'
  obtain ⟨hb',hm'⟩ := ring_back 32 (show 3 ≤ r by omega)
  rw [hb',show (r-3)/3+1 = m+1 by omega] at hw
  exact earlier_key (by omega) (.inl hi) hj (by omega) hw

private theorem softmax_end_site (ht : t < 256) (hj : j < k) :
    Site.tile k i j t wins (if j = 0 then 2397 else 3309) =
      some (.wait (192+8*(t/128)) (i*(k+1)+j+1)) := by
  by_cases hz : j = 0 <;> simp [Site.tile,ht,Site.stage,Site.softmax,hz,hj,Nat.pos_of_ne_zero]

private theorem earlier_softmax_end (hk : 0 < k) (ht : t < 256) (hi : i ≤ n)
    (hm : i*(k+1) = m+2) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧
      siteAt n k t wins p' = some (.wait (192+8*(t/128)) (m+1)) := by
  have hi' : 0 < i := by
    by_contra h
    have he : i = 0 := by omega
    simp [he] at hm
  have hphase : (i-1)*(k+1)+(k-1)+1 = m+1 := by
    have := pred_mul_add (k := k+1) hi'
    omega
  exact earlier_outer hi' hi (by rw [← hphase]; exact softmax_end_site ht (by omega))

private theorem earlier_softmax_sum (hk : 0 < k) (ht : t < 256) (hi : i+1 ≤ n)
    (hj : j ≤ k) (hm : i*k+j+1 = m+2) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait (80+8*(t/128)) (m+1)) := by
  let i' := m/k
  let j' := m%k
  have hj' : j' < k := Nat.mod_lt _ hk
  have hkey : i'*k+j' = m := by simpa [i',j',Nat.mul_comm] using Nat.div_add_mod m k
  refine earlier_key (i' := i') (j' := j') (pc' := if j' = 0 then 1176 else 2531)
    (by omega) (.inl hi) hj (by omega) ?_
  by_cases hz : j' = 0 <;> (try simp [hz] at hkey) <;>
    simp [Site.tile,ht,Site.stage,Site.softmax,hz,hj',Nat.pos_of_ne_zero,hkey]

private theorem earlier_softmax_correction (ht : t < 256) (hi : i+1 ≤ n)
    (hj : j < k) (hp : 1175 < pc) (hm : i*(k+1)+j+1 = m+2) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧
      siteAt n k t wins p' = some (.wait (192+8*(t/128)) (m+1)) := by
  have hphase : i*(k+1)+j = m+1 := by omega
  by_cases hz : j = 0
  · subst j
    exact earlier_tile (p := ⟨i+1,0,pc⟩) (j := 0) (pc := 1175) hi (.inr ⟨rfl,.inr ⟨rfl,hp⟩⟩)
      (by simpa [Site.tile,ht,Site.stage,Site.softmax] using hphase)
  have hw := softmax_end_site (i := i) (wins := wins) ht (show j-1 < k by omega)
  rw [show i*(k+1)+(j-1)+1 = m+1 by omega] at hw
  exact earlier_tile (p := ⟨i+1,j,pc⟩) (j := j-1) hi (.inr ⟨rfl,.inl (show j-1 < j by omega)⟩) hw

/-- These MMA waits count keys at the positions from one through the tail. -/
private theorem earlier_mma_sum {loop tail : Nat} (ht : 384 ≤ t) (ht' : t < 416)
    (hi : i+1 ≤ n) (hj : 0 < j) (hj' : j ≤ k) (hm : i*k+j = m+2)
    (hloop : 753 ≤ loop ∧ loop < 989) (htail : 989 ≤ tail)
    (wl : ∀ a c, Site.mma k a c wins loop = some (.wait b (a*k+c)))
    (wt : ∀ a c, Site.mma k a c wins tail = some (.wait b (a*k+c))) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  have htile (a c label : Nat) : Site.tile k a c t wins label =
      if Site.stage k c label 753 989 then Site.mma k a c wins label else none := by
    simp [Site.tile,show ¬t < 256 by omega,Nat.not_lt.mpr ht,ht']
  by_cases he : j = 1
  · have hi' : 0 < i := by
      by_contra h
      have hz : i = 0 := by omega
      simp [hz,he] at hm
    have hphase : (i-1)*k+k = m+1 := by rw [pred_mul_add hi']; omega
    apply earlier_outer (j' := k) (pc' := tail) hi' (by omega)
    rw [htile,ite_eq_left (by simp [Site.stage,show ¬tail < 753 by omega,Nat.not_lt.mpr htail]),wt,hphase]
  have hphase : i*k+(j-1) = m+1 := by omega
  apply earlier_tile (p := ⟨i+1,j,pc⟩) (j := j-1) (pc := loop) hi (.inr ⟨rfl,.inl (show j-1 < j by omega)⟩)
  rw [htile,ite_eq_left (by simp [Site.stage,Nat.not_lt.mpr hloop.1,hloop.2,
    show 0 < j-1 by omega,show j-1 < k by omega]),wl,hphase]

private theorem softmax_previous (hk : 0 < k) (ht : t < 256) (hi : i+1 ≤ n)
    (hs : Site.stage k j pc 2531 3449) (hw : Site.softmax k i j t wins pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  simp only [Site.softmax] at hw
  split at hw <;> (try split at hw) <;>
    simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    simp [Site.stage] at hs
    first
    | exact earlier_softmax_end hk ht (by omega) (by simpa [hs] using hm)
    | exact earlier_softmax_sum hk ht hi (by omega) hm
    | exact earlier_softmax_correction ht hi (by omega) (by decide) hm

private theorem correction_previous (ht : 256 ≤ t) (ht' : t < 384) (hi : i+1 ≤ n)
    (hs : Site.stage k j pc 3562 4019) (hw : Site.correction k i j t pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  have same (hp : 0 < i) (hw' : Site.correction k (i-1) j t pc = some (.wait b (m+1))) :
      ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) :=
    earlier_outer (j' := j) (pc' := pc) hp (by omega) (by
      simpa [Site.tile,Nat.not_lt.mpr ht,ht',hs] using hw')
  simp only [Site.correction] at hw
  split at hw <;> simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    exact same (by omega) (by simp [Site.correction]; omega)

private theorem mma_previous (hk : 0 < k) (ht : 384 ≤ t) (ht' : t < 416) (hi : i+1 ≤ n)
    (hs : Site.stage k j pc 753 989) (hw : Site.mma k i j wins pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  have same (hp : 0 < i) (hw' : Site.mma k (i-1) j wins pc = some (.wait b (m+1))) :
      ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) :=
    earlier_outer (j' := j) (pc' := pc) hp (by omega) (by
      simpa [Site.tile,show ¬t < 256 by omega,Nat.not_lt.mpr ht,ht',hs] using hw')
  simp only [Site.mma] at hw
  split at hw <;> (try split at hw) <;>
    simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    simp [Site.stage] at hs
    first
    | exact earlier_mma_ring hk ht ht' hi (by omega) (by omega) hm
    | exact same (by omega) (by simp [Site.mma]; omega)
    | exact earlier_mma_sum (loop := 757) (tail := 1001) ht ht' hi (by omega) (by omega) hm
        (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
    | exact earlier_mma_sum (loop := 794) (tail := 1038) ht ht' hi (by omega) (by omega) hm
        (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
    | exact earlier_mma_sum (loop := 876) (tail := 1050) ht ht' hi (by omega) (by omega) hm
        (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
    | exact earlier_mma_sum (loop := 906) (tail := 1080) ht ht' hi (by omega) (by omega) hm
        (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem epilogue_previous (ht : 416 ≤ t) (ht' : t < 448) (hi : i+1 ≤ n)
    (hw : Site.epilogue i t pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨i+1,0,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  have same (hp : 0 < i) (hw' : Site.epilogue (i-1) t pc = some (.wait b (m+1))) :
      ∃ p', p' < (⟨i+1,0,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) :=
    earlier_outer (j' := 0) (pc' := pc) hp (by omega) (by
      simpa [Site.tile,show ¬t < 256 by omega,show ¬t < 384 by omega,Nat.not_lt.mpr ht,ht'] using hw')
  simp only [Site.epilogue] at hw
  split at hw <;> simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    exact same (by omega) (by simp [Site.epilogue]; omega)

private theorem loader_previous (hk : 0 < k) (ht : 448 ≤ t) (ht' : t < 480) (hi : i+1 ≤ n)
    (hs : Site.stage k j pc 428 509) (hw : Site.loader k i j wins pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  have same (hp : 0 < i) (hw' : Site.loader k (i-1) j wins pc = some (.wait b (m+1))) :
      ∃ p', p' < (⟨i+1,j,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) :=
    earlier_outer (j' := j) (pc' := pc) hp (by omega) (by
      simpa [Site.tile,show ¬t < 256 by omega,show ¬t < 384 by omega,
        show ¬t < 416 by omega,Nat.not_lt.mpr ht,ht',hs] using hw')
  simp only [Site.loader] at hw
  split at hw <;> (try split at hw) <;>
    simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    simp [Site.stage] at hs
    first
    | exact earlier_loader_ring hk ht ht' (.inl rfl) (by omega) (.inl hi) (by omega) (by omega) hm
    | exact earlier_loader_ring hk ht ht' (.inr rfl) (by omega) (.inl hi) (by omega) (by omega) hm
    | exact same (by omega) (by simp [Site.loader]; omega)

private theorem drain_previous (hk : 0 < k) (hw : Site.drain n k t wins pc = some (.wait b (m+2))) :
    ∃ p', p' < (⟨n+1,0,pc⟩ : Point) ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  simp only [Site.drain] at hw
  split at hw <;> (try split at hw) <;>
    simp only [Option.some.injEq,Site.wait.injEq,reduceCtorEq] at hw
  all_goals
    obtain ⟨rfl,hm⟩ := hw
    first
    | exact earlier_loader_ring hk (by omega) (by omega) (.inr rfl) le_rfl (.inr rfl)
        (Nat.zero_le _) (by omega) hm
    | exact earlier_softmax_end hk (by assumption) le_rfl hm
    | exact earlier_outer (j' := 0) (pc' := 359) (by omega) le_rfl (by
        simp [Site.tile,Site.stage,Site.loader,show ¬t < 256 by omega,show ¬t < 384 by omega,
          show ¬t < 416 by omega,show ¬t < 448 by omega,show t < 480 by omega]; omega)
    | exact earlier_outer (j' := k) (pc' := 4399) (by omega) le_rfl (by
        simp [Site.tile,Site.stage,Site.correction,show ¬t < 256 by omega,show t < 384 by omega]; omega)

/-- Counted from the first phase which can answer positively on stale parity. -/
theorem previous_query {n k t b m : Nat} {wins : Bool} {p : Point} (hk : 0 < k) (ht : t < 512)
    (hl : siteAt n k t wins p = some (.wait b (m+2))) :
    ∃ p', p' < p ∧ siteAt n k t wins p' = some (.wait b (m+1)) := by
  obtain ⟨_|i,j,pc⟩ := p
  · simp only [siteAt,ite_true] at hl
    split at hl <;> try contradiction
    simp only [Site.entry] at hl
    split at hl <;> (try split at hl) <;> simp only [Option.some.injEq,reduceCtorEq] at hl
  simp only [siteAt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at hl
  split at hl
  · simp only [Site.tile] at hl
    split_ifs at hl <;> first
    | exact softmax_previous hk (by assumption) (by assumption) (by assumption) hl
    | exact correction_previous (by omega) (by assumption) (by assumption) (by assumption) hl
    | exact mma_previous hk (by omega) (by assumption) (by assumption) (by assumption) hl
    | subst j; exact epilogue_previous (by omega) (by assumption) (by assumption) hl
    | exact loader_previous hk (by omega) (by assumption) (by assumption) (by assumption) hl
  split at hl <;> try contradiction
  rename_i he
  obtain ⟨he,rfl⟩ := he
  cases he
  exact drain_previous hk hl

end Lachesis.FA4.Protocol
