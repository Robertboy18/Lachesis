import Proofs.Kit.Realizable.Frontier
import Proofs.Kit.Realizable.TailBatch

/-!
# A full warp with no CTA barrier duty

Only the allocator and cluster-round words can decide a tail's ability
to return. The warp has not changed either when its lanes finish their
internal waits. In the stalled case they stay fixed through the other
groups' pending work.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d}

theorem Lane.Ready.congr {t : Th ℓ} {M N : Mem} {j : Lane.Duty}
    (eq : ∀ l, FixedWord l → N l = M l) :
    Lane.Ready a t M j ↔ Lane.Ready a t N j := by
  have read (l : Loc) (h : FixedWord l) (v : Val) :
      Mem.Read d M [l] v ↔ Mem.Read d N [l] v := by
    constructor
    · exact fun x => Mem.Read.congr x (by intro _ hl; obtain rfl := List.mem_singleton.mp hl; exact (eq _ h).symm)
    · exact fun x => Mem.Read.congr x (by intro _ hl; obtain rfl := List.mem_singleton.mp hl; exact eq _ h)
  cases j with
  | immediate | cta => exact Iff.rfl
  | cluster | grant =>
    unfold Lane.Ready
    refine exists_congr (fun _ => and_congr ?_ Iff.rfl)
    apply read
    trivial

namespace Frontier

variable (F : Frontier a)

private theorem unchanged {M N : Mem} {us : List (Th ℓ)}
    (keep : ∀ l, ¬Cell l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l) :
    ∀ l, FixedWord l → N l = M l := by
  intro l h
  exact keep l (by rintro ⟨_,_,_,rfl⟩; exact h) (by intro _ _ eq; subst l; exact h)

theorem noncta {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d) (good : ∀ u ∈ F.crew, F.Good u)
    {t : Th ℓ} (ht : t ∈ F.crew) (full : F.Full t)
    (other : ∀ b k wait, F.duty t ≠ .cta b k wait)
    (start : ∀ M : Mem, M.Ok → (M (a.slot t)).2 = .arrived 0 → F.Synced (F.lanes t) M) :
    (P ∨ Faults ℓ d) ∨ Parked a F.offers {u | u ∈ F.lanes t} {a.slot t} := by
  have active (u) (hu : u ∈ F.lanes t) := (F.mem.mp hu).1
  have duty (u) (hu : u ∈ F.lanes t) :
      F.duty t = F.duty u := (F.uniform hc ht (active u hu) (F.slot t u hu).symm (good t ht)).2.2
  obtain ⟨all,leader,_⟩ := F.full full
  have peers (u) (hu : u ∈ F.lanes t) := (peers_same (F.slot t u hu)).trans full
  have decideTail {N : Mem} (ok : N.Ok) {xs : Timeline (Th ℓ)}
      (on_ : ∀ u ∈ F.lanes t, (N (a.slot u)).2 = .arrived ((ℓ.prog d).env u).peers ∧
        Lane.Tail d ((ℓ.prog d).env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) :=
    Lane.tails geo ok _ (F.nodup t) (F.slot t) peers leader
      ((on_ _ (F.self ht)).1.trans (congrArg Val.arrived full)) other
      (fun _ h => (F.present _ ht).grant h)
      (fun u => F.After u (Timeline.column xs u))
      (fun u hu => (duty _ hu).symm ▸ (on_ _ hu).2)
  have init : (a.memory (a.slot t)).2 = .arrived 0 := by rw [a.fresh_value]
  by_cases yes : Lane.Ready a t a.memory (F.duty t)
  · obtain ⟨xs,scan,ok,keep,on_,off⟩ := start _ (a.memory_ok geo) init
    obtain ⟨ys,scan',bar,inside,out⟩ := (decideTail ok on_).1
      ((Lane.Ready.congr (unchanged keep)).mp yes)
    left
    apply F.finish advance geo hc (us := F.lanes t) (List.ne_nil_of_mem (F.self ht)) active
      (fun u hu v eq _ => all v (eq.symm.trans (F.slot t u hu))) (xs ++ ys)
    · rw [Timeline.events_append]
      exact scan.append scan'
    · intro c b
      rw [Timeline.events_append,List.foldl_append,bar c b,
        keep _ (by simp [Cell]) (by intro _ _ h; cases h)]
      exact a.credit c b
    · intro u hu
      obtain ⟨ys,hp,hcol⟩ := inside u hu
      rw [Timeline.column_append,hcol]
      exact hp.served
    · intro u hu
      rw [Timeline.column_append,off _ hu,out _ hu]
      rfl
  · right
    constructor
    · intro l hl
      obtain rfl := Set.mem_singleton_iff.mp hl
      exact ⟨(by rintro ⟨_,_,_,he⟩; cases he),id⟩
    intro M hm ret
    obtain ⟨xs,scan,ok,keep,on_,off⟩ := start M hm ((congrArg Prod.snd (ret _ (.inl rfl))).trans init)
    let N := (Timeline.events xs).foldl Effect.advance M
    have eq (l) (h : FixedWord l) : N l = a.memory l :=
      (unchanged keep l h).trans (ret l (.inr h))
    have no : ¬Lane.Ready a t N (F.duty t) := mt (Lane.Ready.congr eq).mpr yes
    refine ⟨xs,scan,ok,?_,?_,off⟩
    · intro l hl hc'
      exact keep l hc' (fun u hu he => hl (he.trans (F.slot t u hu)))
    · intro u hu
      obtain ⟨ys,hp,blocked⟩ := (decideTail ok on_).2 no _ hu
      have stuck := hp.park (k := 0) (N := N) (R := {a.slot t}) (fun L hL fixed =>
        blocked L hL (fixed _ (.inl rfl)) (fixed _ (.inr trivial)) (fixed _ (.inr trivial)))
      simpa only [List.take_zero,List.append_nil] using stuck

end Frontier

end Lachesis.Realizable
