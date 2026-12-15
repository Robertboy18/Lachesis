import Proofs.FA4.Output.History

/-! # The value of a statistics exchange

The store and the load of the same row and round have the same footprint.
Other writers in the same lane are either earlier stores, or must wait for
the correction lane to release this round. This also covers the two final
statistics by the same argument.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Stats

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b b' : Cell ℓ} {t u : Thread ℓ} {w x r : E}

private theorem phase_lt (he : b.extra = b'.extra) (h : b.point true < b'.point true) :
    b.phase < b'.phase := by
  change Point.Lt _ _ at h
  have hi : b.i < b'.i ∨ b.i = b'.i ∧ b.j < b'.j := by
    simp only [Cell.point,Cell.request,Request.pc,Point.Lt,he] at h
    split_ifs at h <;> simp only [beq_iff_eq] at * <;> omega
  unfold Cell.phase
  rcases hi with hi|⟨hi,hj⟩
  · have hs := Nat.mul_le_mul_right (keys ℓ+1) hi
    rw [Nat.succ_mul] at hs
    have := b.end_le
    omega
  · rw [hi]; omega

variable (H : History d f G)

include H

theorem statistics : Stats.Trace d f :=
  Stats.trace H.book.input.decode H.book.input.contract (H.book.check Cut.Labels.stats)

theorem statistic_rf (hw : Hit f G t b true w) (hr : Hit f G u b false r)
    (hc : t.1 = u.1) {z : Nat} (hz : G.wv w = .num z) (hzb : z < 2^32) :
    (∀ l, G.In r l → G.rf w l r) ∧ G.rv r = G.wv w := by
  classical
  obtain ⟨_,_,ew⟩ := hw.event
  obtain ⟨_,_,er⟩ := hr.event
  have hi : ¬G.IsInit w := by simp [Exec.IsInit,ew]
  have hj : ¬G.IsInit r := by simp [Exec.IsInit,er]
  have pw : G.proxy w = .generic := by simp [Exec.proxy,ew]
  have pr : G.proxy r = .generic := by simp [Exec.proxy,er]
  have tw : G.tcgen05 w = false := by simp [Exec.tcgen05,ew]
  have tr : G.tcgen05 r = false := by simp [Exec.tcgen05,er]
  obtain ⟨p,hp,hs⟩ := hw.uses.send f
  obtain ⟨q,hq,hl⟩ := hr.uses.receive f
  have send := H.matrix.bar hs hl hr.point.reached hq hc le_rfl
  have path := Staging.transfer H.matrix send hw.point hr.point hp hq tw tr
  have hfp : G.fp r = four u.1 b.addr := by simp [Exec.fp,er,Ev.fp]
  suffices (∀ l, G.In r l → G.rf w l r) ∧ ((((G.wv w).obj = true ∧ G.fp r ≠ []) ∨
      ∃ m k, G.wv w = .num m ∧ (∀ l ∈ G.fp r, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp r).length)) →
      G.rv r = G.wv w) from
    ⟨this.1,this.2 (.inr ⟨z,8,hz,fun l hl => by
      rw [hfp] at hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      rw [H.matrix.events.space]
      rfl,by rw [hfp]; exact hzb⟩)⟩
  refine Exec.read_between H.matrix.admitted (hr.read.mpr rfl) hj (by simp [Exec.IsNc,er])
    (hw.writes.mpr rfl) hi (by simp [Exec.fp,ew,er,hc,Ev.fp])
    (H.matrix.admitted.base_cause path hi pw pr) (H.matrix.admitted.base_ne path hi) ?_
  rintro x hx ⟨l,lx,lr⟩ hn hne _
  have use : Stats.Touch f G x := by
    have h := H.book.uses H.matrix.events hn lx
    obtain ⟨j,hj,rfl⟩ := hr.byte.mp lr
    have := b.bounds
    simp only [shared,Cut.Uses] at h
    split_ifs at h <;> first | exact h | omega
  obtain ⟨v,b',wr,hx'⟩ := use
  obtain rfl := hx'.writes.mp hx
  obtain ⟨hc',hrow,hextra⟩ := hr.overlap hx' lr lx
  have ht : t = v := Prod.ext (hc.trans hc') (Fin.ext
    ((show t.2.val = b.row from hw.uses.2).trans (hrow.trans (show v.2.val = b'.row from hx'.uses.2).symm)))
  subst v
  obtain ⟨_,_,ex⟩ := hx'.event
  have tx : G.tcgen05 x = false := by simp [Exec.tcgen05,ex]
  have px : G.proxy x = .generic := by simp [Exec.proxy,ex]
  rcases Point.trichotomy (b'.point true) (b.point true) with h|h|h
  · exact .inl (H.matrix.admitted.base_cause
      (Exec.path_plain (hx'.point.po H.matrix.events.upTo hw.point h) (.inl tx) tw) hn px pw)
  · have he := hx'.point
    rw [h] at he
    obtain ⟨i,h₁,h₂⟩ := hw.point.reached
    have hg := List.getElem?_eq_getElem h₁
    obtain ⟨_,hv⟩ := H.statistics.record hg hw.uses h₂
    exact (hne (he.same_event hw.point H.matrix.events.upTo hg h₂ (by rw [hv]; rfl))).elim
  · obtain ⟨a,ha,hs⟩ := hr.uses.retire f
    obtain ⟨z,hz,hl⟩ := hx'.uses.reuse f
    rw [hrow] at hs
    have link := H.matrix.arrive hs hl (H.reached (H.matrix.labels.prior hl.role)) hc' (phase_lt hextra h)
    exact .inr (H.matrix.admitted.base_cause
      (Staging.transfer H.matrix link hr.point hx'.point ha hz tr tx) hj pr px)

#print axioms statistic_rf

end Lachesis.FA4.Out.History
