import Proofs.Kit.Realizable.History
import Proofs.Kit.Realizable.Meetings

/-!
# Memory and accesses of a prefix

Reserve new keys above all old ones. Read a fresh meeting slot from the
cut's snapshot, and project thread and unit accesses to scan effects.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)
open Lachesis.Real

variable {ℓ : KLaunch} {d : KDecoded}

namespace Prefix

variable (p : Prefix ℓ d)

/-- Reserve all keys above one common bound for the next batch. -/
noncomputable def nextKey : Nat :=
  1 + ∑ t : Th ℓ, ∑ x : Fin (M p.rs) × Fin (M p.rs) × Fin (M p.rs),
    p.key t x.1 x.2.1 x.2.2

theorem key_lt {n : Name (Th ℓ) Loc} (h : Good p.rs n) : keyOf p.key n < p.nextKey := by
  have top (t : Th ℓ) (i k j : Nat) (hi : i < M p.rs) (hk : k < M p.rs) (hj : j < M p.rs) :
      p.key t i k j < p.nextKey := by
    let F (t : Th ℓ) (x : Fin (M p.rs) × Fin (M p.rs) × Fin (M p.rs)) := p.key t x.1 x.2.1 x.2.2
    have h1 := Finset.single_le_sum (f := F t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨i,hi⟩,⟨k,hk⟩,⟨j,hj⟩))
    have h2 := Finset.single_le_sum (f := fun u => ∑ x, F u x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
    exact lt_of_le_of_lt (h1.trans h2) (by unfold nextKey; rw [Nat.add_comm]; exact Nat.lt_succ_self _)
  cases n with
  | init l => simp only [keyOf,nextKey]; omega
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    have hx' := ownAt_mem hx
    exact top t i k j (lt_trans (positions_prefix (List.prefix_refl _) hx').2 (len_lt t))
      (bound hx').1 (bound hx').2
  | unit t i u j =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h
    have ⟨hi,hu,_⟩ := unit_lt hb
    exact top t i 0 u hi (by omega) hu

end Prefix

namespace Cut

variable (a : Cut ℓ d)

theorem fresh_value (t : Th ℓ) : a.memory (a.slot t) = ([a.slot t], .arrived 0) := by
  obtain ⟨w,_,_,hl,he,_⟩ := a.snapshot (a.slot t)
  obtain ⟨l,hw⟩ := Real.On.isInit (a.fresh t _ le_rfl w hl)
  change w = _ at hw
  subst w
  obtain rfl := Real.fp_init hl
  exact he.symm

end Cut

/-! ## Access projections of the actual events

Resolve a copy's source inside the issuing record. This calculation also
applies to any selected execution once its event map has been checked. -/

variable {T E : Type} [DecidableEq T]
  {G : Exec (ids T Nat Nat Loc) E} {e : E}

theorem own_matches {t : T} {i k : Nat} {a : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,i) k (.acc a)) : Matches G e (effect Empty.elim a) := by
  obtain ⟨fp,op⟩ := a
  constructor
  · simp [Exec.fp,he,effect,Ev.fp]
  · cases op <;> simp [Exec.Reads,Exec.rv,Exec.acc?,he,effect,Op.mapR,Op.rv?,Op.reads]
  · cases op <;> simp [Exec.acc?,Exec.Writes,Exec.wv,he,Op.mapR,
      Op.writes,effect,writeVal]
  · simp [Exec.acc?,he,effect]

theorem nonwrite {I : Ids} {G : Exec I E} {w : E} (h : ¬G.Writes w) : G.wv w = .num 0 := by
  unfold Exec.Writes at h
  unfold Exec.wv
  cases he : G.ev w <;> simp only [he, not_true_eq_false] at h
  all_goals
    cases ha : G.acc? w with
    | none => rfl
    | some a =>
      obtain ⟨_,op⟩ := a
      cases op <;> simp [ha,Op.writes] at h ⊢

namespace Prefix

variable (p : Prefix ℓ d)

/-- A unit access, including the matching value of a copy. -/
theorem unit_matches {t : Th ℓ} {i u j : Nat} {r : StepOut Loc} {bs : List (Access Loc Nat .unit)}
    {b : Access Loc Nat .unit} {e : Node p.rs}
    (he : e.val = .unit t i u j) (hr : (p.rs t)[i]? = some r) (hu : r.unit[u]? = some bs)
    (hb : bs[j]? = some b) :
    Matches p.full e (effect (unitRead bs) b) := by
  have h : unitAt p.rs t i u j = some b := by simp [unitAt,hr,hu,hb]
  have hg : Good p.rs (.unit t i u j) := Option.isSome_iff_exists.mpr ⟨_,h⟩
  obtain rfl : e = ⟨_,hg⟩ := Subtype.ext he
  have ev := Real.ev_unit (P := ℓ.prog d) (ρ := p.rank) hg h
  have val (s : Nat) {fp : List Loc} (eq : b.op = .copy s) (hfp : b.fp = fp) :
      p.full.rv (pick p.rs id ⟨_,hg⟩ (.unit t i u s)) = unitRead bs s := by
    obtain ⟨l,o,v,hs⟩ := (closed (p.run t) r (List.mem_of_getElem? hr)).2
      bs (List.mem_of_getElem? hu) j fp s (by rw [hb,← eq,← hfp])
    have hs' : unitAt p.rs t i u s = some ⟨l,.read .weak (.feed o) v⟩ := by simp [unitAt, hr, hu, hs]
    have hs'' : Good p.rs (.unit t i u s) := Option.isSome_iff_exists.mpr ⟨_,hs'⟩
    change p.full.rv (pick p.rs (fun e => e) ⟨_,hg⟩ _) = _
    rw [pick_node hs'']
    simp only [full,Exec.rv,Exec.acc?,Real.ev_unit hs'' hs',Op.mapR,Op.rv?,unitRead,hs]
    rfl
  obtain ⟨fp,op⟩ := b
  cases op with
  | copy s =>
    have hv := val s (fp := fp) rfl rfl
    constructor <;>
      simp [full,Exec.fp,Exec.acc?,Exec.Reads,Exec.Writes,Exec.rv,Exec.wv,ev,Op.mapR,Op.rv?,Op.reads,
        Op.writes,Op.blocks,effect,writeVal]
    exact hv.symm
  | _ =>
    constructor <;>
      simp [full,Exec.fp,Exec.acc?,Exec.Reads,Exec.Writes,Exec.rv,Exec.wv,ev,Op.mapR,Op.rv?,Op.reads,
        Op.writes,effect,writeVal]

theorem thread_matches {t : Th ℓ} {i k j : Nat} {e : Node p.rs} {a : Access Loc Empty .thread}
    (he : e.val = .own t i k j) (h : ownAt p.rs t i k j = some (.acc a)) :
    Matches p.full e (effect Empty.elim a) := by
  have hg : Good p.rs (.own t i k j) := Option.isSome_iff_exists.mpr ⟨_,h⟩
  obtain rfl : e = ⟨_,hg⟩ := Subtype.ext he
  exact own_matches (Real.ev_own hg h)

theorem own_access {t : Th ℓ} {i k j : Nat} {e : Node p.rs} {x : Ev Loc}
    (he : e.val = .own t i k j) (h : ownAt p.rs t i k j = some x) (mem : p.full.IsMemOp e) :
    ∃ a, x = .acc a := by
  have hg : Good p.rs (.own t i k j) := Option.isSome_iff_exists.mpr ⟨_,h⟩
  obtain rfl : e = ⟨_,hg⟩ := Subtype.ext he
  cases x <;> simp [full, Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, Real.ev_own hg h] at mem ⊢

end Prefix

end Lachesis.Realizable
