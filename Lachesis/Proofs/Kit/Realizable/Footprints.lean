import Proofs.Kit.Realizable.Projection
import Proofs.Kit.Realizable.LayoutRecord

/-!
# Write invariants of the selected events

A selected write never repeats a location of its footprint, so the scan's
memory records duplicate-free footprints.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)
open Lachesis.Real

variable {ℓ : KLaunch} {d : KDecoded}

section

variable {T E R : Type} [DecidableEq T] {G : Exec (ids T Nat Nat Loc) E}
  {e : E} {p : Perf} {a : Access Loc R p} {read : R → Val}

theorem Matches.proper (h : Matches G e (effect read a)) (ha : Single.Proper a)
    (hw : G.Writes e) : (G.fp e).Nodup := by
  by_cases hy : a.op.writes
  · rw [h.fp]
    exact ha hy
  · have eq := (h.write _).mpr ⟨hw,rfl⟩
    simp [effect,hy] at eq

end

namespace Prefix

variable (p : Prefix ℓ d) (geo : Layout.Facts ℓ d)

include geo in
theorem proper {e : Node p.rs} (hw : p.full.Writes e) : (p.full.fp e).Nodup := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init l =>
    exact List.nodup_singleton _
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨a,rfl⟩ := p.own_access (e := ⟨_,hg⟩) rfl hx (.inr hw)
    have hm := p.thread_matches (e := ⟨_,hg⟩) rfl hx
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,row,hrow,hj⟩ := hx
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
    have good := proper_record geo hv
    have hmem : Ev.acc a ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
    exact hm.proper (good.actions _ hmem).proper hw
  | unit t i u j =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hg
    simp only [unitAt,Option.bind_eq_some_iff] at ha
    obtain ⟨r,hr,bs,hbs,hj⟩ := ha
    have hm := p.unit_matches (e := ⟨_,hg⟩) rfl hr hbs hj
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
    have good := proper_record geo hv
    exact hm.proper (good.work _ (List.mem_of_getElem? hbs) _ (List.mem_of_getElem? hj)).2 hw

end Prefix

namespace Cut

variable (a : Cut ℓ d)

theorem memory_ok (geo : Layout.Facts ℓ d) : a.memory.Ok := by
  intro l
  obtain ⟨_,_,hw,_,he,_⟩ := a.snapshot l
  rw [← he]
  exact a.proper geo hw

end Cut

end Lachesis.Realizable
