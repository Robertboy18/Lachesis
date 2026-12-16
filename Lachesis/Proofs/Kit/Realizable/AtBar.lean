import Proofs.Kit.Realizable.Frontier
import Proofs.Kit.Realizable.CtaTail

/-!
# Choosing full warps at one CTA barrier

Use each warp's representative only for the count. The actual arrival
list contains every lane with its own weight. The decision depends
solely on the initial value at this word, so the caller can synchronize
the selected warps before running the resulting tail.
-/

namespace Lachesis.Realizable.Frontier

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d} (F : Frontier a)

def count (t : Th ℓ) := match F.duty t with
  | .cta _ k _ => k
  | _ => 0

def AtBar (c : Nat) (b : Fin 16) (wait : Bool) (t : Th ℓ) :=
  t ∈ F.crew ∧ F.Full t ∧ t.1.val = c ∧ F.duty t = .cta b (F.count t) wait

theorem distinct {qs : List (Th ℓ)} (nd : (qs.map a.slot).Nodup) :
    (qs.flatMap F.lanes).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => F.nodup t,?_⟩
  rw [List.Nodup,List.pairwise_map] at nd
  apply nd.imp
  intro t u ne
  exact List.disjoint_left.mpr fun x hx hy =>
    ne ((F.slot _ _ hx).symm.trans (F.slot _ _ hy))

theorem bar_lane (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait t u} (bar : F.AtBar c b wait t) (hu : u ∈ F.lanes t) :
    u.1.val = c ∧ F.duty u = .cta b (F.count u) wait ∧ F.count u = F.count t := by
  obtain ⟨ht,_,ct,dt⟩ := bar
  obtain ⟨mem,slot⟩ := F.mem.mp hu
  have eq := (F.uniform hc mem ht slot (good _ mem)).2.2
  have k : F.count u = F.count t := by simp only [count,eq]
  exact ⟨(congrArg Fin.val (a.slot_iff.mp slot).1).trans ct,by rw [k,eq,dt],k⟩

theorem arrive (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b t} (bar : F.AtBar c b false t) {M : Mem} (credit : Cut.Credit ℓ M) :
    Batch.Returned d M c b (F.lanes t) F.count false := by
  obtain ⟨s,eq,_⟩ := credit c b
  obtain ⟨aligned,zero⟩ := (F.present _ bar.1).bar bar.2.2.2
  have keys (u) (hu : u ∈ F.lanes t) := (F.bar_lane hc good bar hu).2.2
  refine Batch.arrive (F.nodup t) credit eq (F.full bar.2.1).2.2
    (fun u _ => weight_pos _) ?_ (fun u hu v hv => (keys u hu).trans (keys v hv).symm)
  intro u hu
  rw [keys u hu]
  exact ⟨Nat.pos_of_ne_zero (fun h => by cases zero h),aligned⟩

theorem word (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b} {qs : List (Th ℓ)} (ne : qs ≠ []) (nd : (qs.map a.slot).Nodup)
    (bar : ∀ t ∈ qs, F.AtBar c b true t) :
    (∃ rs : List (Th ℓ), rs.Sublist qs ∧ rs ≠ [] ∧
      ∀ M : Mem, Cut.Credit ℓ M → M (.bar c b) = a.memory (.bar c b) →
        Batch.Returned d M c b (rs.flatMap F.lanes) F.count true) ∨
    (∀ M : Mem, M.Ok → M (.bar c b) = a.memory (.bar c b) →
      ∃ xs : Timeline (Th ℓ),
        let N := (Timeline.events xs).foldl Effect.advance M
        Scan d M (Timeline.events xs) ∧ N.Ok ∧ (∀ l, l ≠ .bar c b → N l = M l) ∧
        (∀ u ∈ qs.flatMap F.lanes, ∃ v w,
          Timeline.column xs u = (Lane.rows (Batch.rowsAt d c b F.count true u v w)).take 1 ∧
          ∀ L : Mem, L (.bar c b) = N (.bar c b) →
            Stalled d L ⟨Batch.rowsAt d c b F.count true u v w,[]⟩ 1) ∧
        (∀ u ∉ qs.flatMap F.lanes, Timeline.column xs u = [])) := by
  let cta := 32 * ((ℓ.nthreads + 31) / 32)
  let weights := fun t => (F.lanes t).map (Batch.weightAt ℓ d)
  obtain ⟨s,eq,aligned,openPhase⟩ := a.credit c b
  have hcta : 0 < cta := by
    obtain ⟨t,_⟩ := List.exists_mem_of_ne_nil qs ne
    have := t.2.isLt
    unfold cta
    omega
  have lt : s.arrived < Batch.target cta s.count := by
    rcases openPhase with h | h
    · rw [h,Batch.target]
      split <;> omega
    · exact h
  have raw (t) (ht : t ∈ qs) : Batch.target cta (F.count t) % 32 = 0 := by
    have h := ((F.present _ (bar t ht).1).bar (bar t ht).2.2.2).1
    unfold Batch.target cta
    split <;> omega
  have pos (t) (_ : t ∈ qs) (w) (hw : w ∈ weights t) : 0 < w := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact weight_pos _
  have sum (t) (ht : t ∈ qs) : (weights t).sum = 32 := (F.full (bar t ht).2.1).2.2
  have lanes (rs : List (Th ℓ)) (sub : rs.Sublist qs) :
      Batch.lanes F.count weights rs =
        (rs.flatMap F.lanes).map (fun u => (F.count u,Batch.weightAt ℓ d u)) := by
    rw [Batch.lanes,List.map_flatMap]
    apply List.flatMap_congr
    intro t ht
    simp only [weights,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro u hu
    rw [(F.bar_lane hc good (bar t (sub.subset ht)) hu).2.2]
  rcases Batch.schedule F.count weights qs hcta aligned lt raw pos sum with
    ⟨rs,sub,nonempty,same,fill⟩ | ⟨same,short⟩
  · rw [lanes rs sub] at same fill
    exact .inl ⟨rs,sub,nonempty,fun M credit he =>
      Batch.release (F.distinct (nd.sublist (sub.map a.slot))) credit
        ((congrArg Prod.snd he).trans eq) same fill⟩
  · rw [lanes qs (List.Sublist.refl _)] at same short
    exact .inr fun M ok he => Batch.pending (F.distinct nd) ok
      ((congrArg Prod.snd he).trans eq) same short

/-! ## Joining a CTA tail to its warps

The internal synchronization touches no CTA word. Use a returning tail
for the selected full warps or park all the arrivals, retaining the
CTA word and the participating warp slots. -/

private theorem untouched {us : List (Th ℓ)} {M N : Mem}
    (same : ∀ l, ¬Cell l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l)
    (c b) : N (.bar c b) = M (.bar c b) :=
  same _ (by simp [Cell]) (by simp [Cut.slot,KLaunch.prog,KLaunch.env,Front.threadEnv])

private theorem after_bar (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait} {qs : List (Th ℓ)} (bar : ∀ t ∈ qs, F.AtBar c b wait t)
    {u} (hu : u ∈ qs.flatMap F.lanes) {pre}
    (tail : Lane.Tail d ((ℓ.prog d).env u) (a.s u) (F.After u pre) (F.duty u))
    (v w : Val) : F.After u pre (Batch.rowsAt d c b F.count wait u v w) := by
  obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ct,duty,_⟩ := F.bar_lane hc good (bar t ht) hu
  rw [duty] at tail
  rw [← ct]
  exact tail v w

private theorem returned {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d)
    (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait} {qs : List (Th ℓ)} (ne : qs ≠ []) (bar : ∀ t ∈ qs, F.AtBar c b wait t)
    (start : F.Synced (qs.flatMap F.lanes) a.memory)
    (finish : ∀ M : Mem, Cut.Credit ℓ M → M (.bar c b) = a.memory (.bar c b) →
      Batch.Returned d M c b (qs.flatMap F.lanes) F.count wait) :
    P ∨ Faults ℓ d := by
  obtain ⟨xs,scan,_,keep,tail,out⟩ := start
  have credit : Cut.Credit ℓ ((Timeline.events xs).foldl Effect.advance a.memory) := by
    intro i j
    rw [untouched keep]
    exact a.credit i j
  obtain ⟨ys,read,final,on,off⟩ := finish _ credit (untouched keep _ _)
  apply F.finish advance geo hc (us := qs.flatMap F.lanes) _ _ _ (xs ++ ys)
  · rw [Timeline.events_append]
    exact scan.append read
  · rw [Timeline.events_append,List.foldl_append]
    exact final
  · intro u hu
    obtain ⟨v,w,he⟩ := on _ hu
    rw [Timeline.column_append,he]
    exact (F.after_bar hc good bar hu (tail u hu).2 v w).served
  · intro u hu
    rw [Timeline.column_append,out _ hu,off _ hu]
    rfl
  · obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil qs ne
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨t,ht,F.self (bar t ht).1⟩)
  · intro u hu
    obtain ⟨t,_,hu⟩ := List.mem_flatMap.mp hu
    exact (F.mem.mp hu).1
  · intro u hu v eq _
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    exact List.mem_flatMap.mpr ⟨t,ht,(F.full (bar _ ht).2.1).1 v
      (eq.symm.trans (F.slot _ _ hu))⟩

theorem arrive_now {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b t} (bar : F.AtBar c b false t) (start : F.Synced (F.lanes t) a.memory) :
    P ∨ Faults ℓ d := by
  refine F.returned advance geo hc good (qs := [t]) (c := c) (b := b) (wait := false)
    (by simp) (by simpa using bar) (by simpa using start) ?_
  intro M credit _
  simpa using F.arrive hc good bar credit

theorem at_word {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {c b} {qs : List (Th ℓ)} (ne : qs ≠ []) (nd : (qs.map a.slot).Nodup)
    (bar : ∀ t ∈ qs, F.AtBar c b true t)
    (start : ∀ rs : List (Th ℓ), rs.Sublist qs → ∀ M : Mem, M.Ok →
      (∀ t ∈ rs, (M (a.slot t)).2 = .arrived 0) → F.Synced (rs.flatMap F.lanes) M) :
    (P ∨ Faults ℓ d) ∨ Parked a F.offers {u | u ∈ qs.flatMap F.lanes}
      {l | l = .bar c b ∨ ∃ t ∈ qs, l = a.slot t} := by
  rcases F.word hc good ne nd bar with ⟨rs,sub,live,finish⟩ | pending
  · exact .inl (F.returned advance geo hc good live (fun t ht => bar t (sub.subset ht))
      (start _ sub _ (a.memory_ok geo) (fun t _ => by rw [a.fresh_value])) finish)
  right
  constructor
  · rintro l (rfl | ⟨t,_,rfl⟩) <;>
      simp [Cell,FixedWord,Cut.slot,KLaunch.prog,KLaunch.env,Front.threadEnv]
  intro M hm same
  have slots (t) (ht : t ∈ qs) : (M (a.slot t)).2 = .arrived 0 := by
    rw [same _ (.inl (.inr ⟨t,ht,rfl⟩)),a.fresh_value]
  obtain ⟨xs,scan,ok,keep,tail,out⟩ := start _ (List.Sublist.refl _) M hm slots
  obtain ⟨ys,read,final,away,on,off⟩ := pending _ ok
    ((untouched keep _ _).trans (same _ (.inl (.inl rfl))))
  refine ⟨xs ++ ys,?_⟩
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨scan.append read,final,?_,?_,?_⟩
  · intro l hl cell
    rw [away l (fun h => hl (.inl h))]
    refine keep l cell ?_
    intro u hu eq
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    exact hl (.inr ⟨t,ht,eq.trans (F.slot _ _ hu)⟩)
  · intro u hu
    obtain ⟨v,w,he,stall⟩ := on _ hu
    rw [Timeline.column_append,he]
    exact (F.after_bar hc good bar hu (tail u hu).2 v w).park
      (fun L _ ret => stall L (ret _ (.inl (.inl rfl))))
  · intro u hu
    rw [Timeline.column_append,out _ hu,off _ hu]
    rfl

end Lachesis.Realizable.Frontier
