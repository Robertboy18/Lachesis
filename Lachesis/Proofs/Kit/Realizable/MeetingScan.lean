import Proofs.Kit.Realizable.Frontier
import Proofs.Kit.Realizable.TailTimeline

/-!
# From offered operands to a scheduled rendezvous

First choose each lane's issued work at the current memory. It uses
only Tensor Memory, leaving the fresh meeting word intact. A failing
instance gives a whole faulting record for each active participant.
For a passing instance, perform all arrivals before testing the count.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d}

theorem Lane.Tail.mono {env : Env Reg Loc} {s : TState Reg} {j : Lane.Duty}
    {P Q : List (List (Ev Loc)) → Prop} (h : Lane.Tail d env s P j)
    (f : ∀ ys, P ys → Q ys) : Lane.Tail d env s Q j := by
  cases j with
  | immediate =>
    intro M hm
    obtain ⟨ys,hp,rest⟩ := h M hm
    exact ⟨ys,f _ hp,rest⟩
  | cta => exact fun u v => f _ (h u v)
  | cluster => exact fun v => f _ (h v)
  | grant =>
    simp only [Lane.Tail] at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      obtain ⟨la,ld,ha,hd,hb,make⟩ := h
      exact ⟨la,ld,ha,hd,hb,fun v b cs u w z hv hs => f _ (make v b cs u w z hv hs)⟩
    · rename_i he
      rw [ite_eq_right he]
      exact fun w => f _ (h w)

theorem Cut.slot_not_cell (a : Cut ℓ d) (t : Th ℓ) : ¬Cell (a.slot t) := by
  rintro ⟨_,_,_,he⟩
  cases he

namespace Frontier

variable (F : Frontier a) {t : Th ℓ}

theorem After.shift {F : Frontier a} {pre : List (List Effect)} {ys zs : List (List (Ev Loc))}
    (h : F.After t pre (ys ++ zs)) : F.After t (pre ++ Lane.rows ys) zs := by
  obtain ⟨r,z,hp,he,hd,hr⟩ := h
  refine ⟨r,z,hp,?_,?_,hr⟩
  · rw [he,Lane.rows,Lane.rows,Lane.rows,List.map_append,List.append_assoc]
  · rw [List.length_append,← List.drop_drop,hd,Lane.rows,List.length_map,List.drop_left]

/-- An argument or site disagreement is visible in every active
participant's check. The issue prefix and the meeting alone can run. -/
theorem failed {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d)
    (ht : t ∈ F.crew) (bad : ¬F.Good t) : P ∨ Faults ℓ d := by
  have no (u) (hu : u ∈ F.lanes t) : ¬F.Good u :=
    fun yes => bad (F.uniform hc (F.mem.mp hu).1 ht (F.slot _ _ hu) yes).1
  let Q := fun (_ : Nat) (N : Mem) => N.Ok ∧ ∀ l, ¬Cell l → N l = a.memory l
  have step (u) (hu : u ∈ F.lanes t) (k : Nat) (N : Mem) (hn : Q k N) :
      ∃ ys, F.Served u ys ∧ Scan d N ys.flatten ∧ Q (k+1) (ys.flatten.foldl Effect.advance N) := by
    obtain ⟨pre,scan,ok,keep,h⟩ := F.ready u (F.mem.mp hu).1 (F.instanceAt u) N hn.1
    have hn' := no u hu
    unfold Good Lane.Good at hn'
    rw [ite_eq_right hn'] at h
    obtain ⟨r,z,made,fault⟩ := h
    refine ⟨pre ++ [[]],⟨r,z,F.posted (F.mem.mp hu).1 made,made.stages_eq.symm,.inl fault⟩,?_⟩
    rw [List.flatten_append,show ([[]] : List (List Effect)).flatten = [] by rfl,List.append_nil]
    exact ⟨scan,ok,fun l hl => (keep l hl).trans (hn.2 l hl)⟩
  obtain ⟨xs,scan,⟨_,keep⟩,done,out⟩ := Lane.visit (F.nodup t) (Q := Q)
    ⟨a.memory_ok geo,fun _ _ => rfl⟩ (P := F.Served) step
  refine F.finish advance geo hc (us := F.lanes t) (List.ne_nil_of_mem (F.self ht))
    (fun _ hu => (F.mem.mp hu).1) ?_ xs scan ?_ done out
  · intro u hu v eq hv
    exact F.mem.mpr ⟨hv.resolve_right (no u hu),eq.symm.trans (F.slot _ _ hu)⟩
  · intro c b
    rw [keep _ (by rintro ⟨_,_,_,e⟩; cases e)]
    exact a.credit c b

/-- The contents of each record after selecting its issue stages. -/
private def Response (t : Th ℓ) (pre : List (List Effect)) (ord : Bool) :=
  ∀ v w, Lane.Tail d ((ℓ.prog d).env t) (a.s t)
    (fun ys => F.After t pre (syncEvs ((ℓ.prog d).env t) (a.s t) (F.arg t) ord
      (F.instanceAt t,v,w) ++ ys)) (F.duty t)

private theorem before (good : ∀ u ∈ F.crew, F.Good u)
    (t : Th ℓ) {M : Mem} (hm : M.Ok) :
    ∃ (xs : Timeline (Th ℓ)) (ord : Th ℓ → Bool),
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ N.Ok ∧ (∀ l, ¬Cell l → N l = M l) ∧
        (∀ u ∈ F.lanes t, F.Response u (Timeline.column xs u) (ord u)) ∧
        (∀ u ∉ F.lanes t, Timeline.column xs u = []) := by
  let Q := fun (_ : Nat) (N : Mem) => N.Ok ∧ ∀ l, ¬Cell l → N l = M l
  have step (u) (hu : u ∈ F.lanes t) (k : Nat) (N : Mem) (hn : Q k N) :
      ∃ ys, (∃ ord, F.Response u ys ord) ∧ Scan d N ys.flatten ∧ Q (k+1) (ys.flatten.foldl Effect.advance N) := by
    have hmem := (F.mem.mp hu).1
    obtain ⟨pre,scan,ok,keep,h⟩ := F.ready u hmem (F.instanceAt u) N hn.1
    have yes := good u hmem
    unfold Good Lane.Good at yes
    rw [ite_eq_left yes] at h
    obtain ⟨ord,make⟩ := h
    refine ⟨pre,⟨ord,?_⟩,scan,ok,fun l hl => (keep l hl).trans (hn.2 l hl)⟩
    intro v w
    apply (make v w).mono
    rintro ys ⟨r,z,made,hz⟩
    exact ⟨r,z,F.posted hmem made,made.stages_eq,made.own_drop,hz.imp_right (fun hz => ⟨yes,hz⟩)⟩
  obtain ⟨xs,scan,⟨ok,keep⟩,ready,out⟩ := Lane.visit (F.nodup t) (Q := Q)
    ⟨hm,fun _ _ => rfl⟩ (P := fun u ys => ∃ ord, F.Response u ys ord) step
  choose! ord ho using ready
  exact ⟨xs,ord,scan,ok,keep,ho,out⟩

theorem reach (good : ∀ u ∈ F.crew, F.Good u) (t : Th ℓ)
    {M : Mem} (hm : M.Ok) (fresh : (M (a.slot t)).2 = .arrived 0) :
    ∃ xs : Timeline (Th ℓ),
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ N.Ok ∧ (∀ l, l ≠ a.slot t → ¬Cell l → N l = M l) ∧
      (∀ u ∈ F.lanes t,
        (F.Full t → (N (a.slot u)).2 = .arrived ((ℓ.prog d).env u).peers ∧
          Lane.Tail d ((ℓ.prog d).env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) ∧
        (¬F.Full t → ∃ r z, Posted a F.offers u r z ∧ Timeline.column xs u <+: stages r ∧
          ∀ L : Mem, L.Ok → Retains {a.slot t} N L → Stalled d L r (Timeline.column xs u).length)) ∧
      (∀ u ∉ F.lanes t, Timeline.column xs u = []) := by
  obtain ⟨pre,ord,hpre,ok,keep,ready,out⟩ := F.before good t hm
  have hp (u) (hu : u ∈ F.lanes t) := peers_same (F.slot t u hu)
  obtain ⟨xs,hs,ok',keep',he,make,out'⟩ := Lane.sync_batch ok (F.nodup t) (F.slot t) hp
    (F.size t) (by rw [keep _ (a.slot_not_cell _),fresh]) F.arg F.instanceAt ord
  refine ⟨pre ++ xs,?_⟩
  dsimp only
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨hpre.append hs,ok',fun l hl hn => (keep' l hl).trans (keep l hn),?_,?_⟩
  · intro u hu
    obtain ⟨v,w,hf,hp'⟩ := make u hu
    have tail := ready u hu v w
    rw [Timeline.column_append]
    constructor
    · intro full
      refine ⟨?_,?_⟩
      · rw [F.slot _ _ hu,he,hp _ hu,show ((ℓ.prog d).env t).peers = _ from full]
      · rw [hf full.symm]
        exact tail.mono (fun _ h => h.shift)
    · intro short
      have lt := lt_of_le_of_ne (F.size t) (Ne.symm short)
      obtain ⟨col,st⟩ := hp' lt
      obtain ⟨ys,after⟩ := tail.some ok'
      rw [col]
      exact after.park (k := 1) (fun L _ hl => st L (hl _ (.inl rfl)))
  · intro u hu
    rw [Timeline.column_append,out u hu,out' u hu,List.nil_append]

theorem sync (good : ∀ u ∈ F.crew, F.Good u) (ht : t ∈ F.crew) (full : F.Full t)
    (M : Mem) (hm : M.Ok) (fresh : (M (a.slot t)).2 = .arrived 0) : F.Synced (F.lanes t) M := by
  obtain ⟨xs,scan,ok,keep,cols,out⟩ := F.reach good t hm fresh
  exact ⟨xs,scan,ok,fun l hn hl => keep l (hl t (F.self ht)) hn,
    fun u hu => (cols u hu).1 full,out⟩

theorem incomplete (good : ∀ u ∈ F.crew, F.Good u) (short : ¬F.Full t) :
    Parked a F.offers {u | u ∈ F.lanes t} {a.slot t} := by
  constructor
  · rintro l (rfl : l = a.slot t)
    exact ⟨a.slot_not_cell _,fun h => by cases h⟩
  · intro M hm same
    have he : (M (a.slot t)).2 = .arrived 0 := by rw [same _ (.inl rfl),a.fresh_value]
    obtain ⟨xs,scan,ok,keep,cols,out⟩ := F.reach good t hm he
    exact ⟨xs,scan,ok,keep,fun u hu => (cols u hu).2 short,out⟩

/-- Synchronize whole warps in sequence. One warp may overwrite Tensor
Memory before the next issues its work. Other slots retain their counts,
and no CTA word changes until the tails are served. -/
theorem joined (good : ∀ u ∈ F.crew, F.Good u) {qs : List (Th ℓ)}
    (nd : (qs.map a.slot).Nodup) (all : ∀ u ∈ qs, u ∈ F.crew ∧ F.Full u)
    (M : Mem) (hm : M.Ok) (fresh : ∀ u ∈ qs, (M (a.slot u)).2 = .arrived 0) :
    F.Synced (qs.flatMap F.lanes) M := by
  induction qs generalizing M with
  | nil =>
    exact ⟨[],trivial,hm,fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons t qs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨⟨ht,full⟩,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨xs,scan,ok,keep,on,off⟩ := F.sync good ht full M hm (fresh t List.mem_cons_self)
    have sep (u) (hu : u ∈ F.lanes t) (v) (hv : v ∈ qs.flatMap F.lanes) : a.slot u ≠ a.slot v := by
      obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp hv
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨q,hq,(F.slot _ _ hv).symm.trans (eq.symm.trans (F.slot _ _ hu))⟩)
    have free (q) (hq : q ∈ qs) : ((Timeline.events xs).foldl Effect.advance M (a.slot q)).2 =
        .arrived 0 := by
      rw [keep _ (a.slot_not_cell _)]
      · exact fresh q (List.mem_cons_of_mem _ hq)
      · exact fun u hu => Ne.symm (sep u hu q (List.mem_flatMap.mpr ⟨q,hq,F.self (rest q hq).1⟩))
    obtain ⟨ys,scan',ok',keep',on',off'⟩ := ih nd.2 rest _ ok free
    rw [List.flatMap_cons]
    refine ⟨xs ++ ys,?_⟩
    rw [Timeline.events_append,List.foldl_append]
    refine ⟨scan.append scan',ok',?_,?_,?_⟩
    · intro l hn hl
      rw [keep' _ hn (fun u hu => hl _ (List.mem_append_right _ hu))]
      exact keep _ hn fun u hu => hl _ (List.mem_append_left _ hu)
    · intro u hu
      rw [Timeline.column_append]
      rcases List.mem_append.mp hu with h | h
      · rw [off' u (fun h' => sep u h u h' rfl),List.append_nil,
          keep' _ (a.slot_not_cell _) (sep u h)]
        exact on u h
      · rw [off u (fun h' => sep u h' u h rfl),List.nil_append]
        exact on' u h
    · intro u hu
      rw [Timeline.column_append,off u (fun h => hu (List.mem_append_left _ h)),
        off' u (fun h => hu (List.mem_append_right _ h)),List.nil_append]

end Frontier

end Lachesis.Realizable
