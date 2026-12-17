import Proofs.Exist.Serial

/-!
# Scheduling whole stages

A timeline is a list of thread-labelled stages. Its projection at one
thread fixes that thread's successive stages. The position in the list
gives a monotone key, with all unscheduled stages put last.
-/

namespace Lachesis.Exist

abbrev Timeline (T L : Type) := List (T × List (Effect L))

namespace Timeline

variable {T L : Type} [DecidableEq T] (xs : Timeline T L) (t : T)

def column := xs.filterMap fun p => if p.1 = t then some p.2 else none

def events (xs : Timeline T L) := xs.flatMap Prod.snd

def atThread (t : T) (es : List (List (Effect L))) : Timeline T L := es.map (t,·)

theorem column_append (ys : Timeline T L) :
    column (xs ++ ys) t = column xs t ++ column ys t := by simp [column]

omit [DecidableEq T] in
theorem events_append (ys : Timeline T L) : events (xs ++ ys) = events xs ++ events ys := by
  simp [events]

theorem column_at (u : T) (es : List (List (Effect L))) :
    column (atThread t es) u = if t = u then es else [] := by
  by_cases h : t = u <;> simp [column, atThread,List.filterMap_map,h]

omit [DecidableEq T] in
theorem events_at (es : List (List (Effect L))) : events (atThread t es) = es.flatten := by
  simp [events, atThread, List.flatMap_map]

def track := xs.zipIdx.filter (fun p => decide (p.1.1 = t))

theorem column_track : (track xs t).map (fun p => p.1.2) = column xs t := by
  unfold track column
  conv => rhs; rw [← List.zipIdx_map_fst 0 xs]
  rw [List.filterMap_map]
  generalize xs.zipIdx = ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    by_cases h : a.1.1 = t <;> simp [h,ih]

def stamp (k : Nat) : Nat := (((track xs t)[k]?).map Prod.snd).getD xs.length

theorem zip_order {α : Type} (ys : List α) :
    ys.zipIdx.Pairwise fun a b => a.2 < b.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simpa using lt

theorem track_order : (track xs t).Pairwise fun a b => a.2 < b.2 :=
  (zip_order xs).filter _

theorem stamp_mono : Monotone (stamp xs t) := by
  intro k j le
  rcases le.eq_or_lt with rfl | h
  · exact le_rfl
  unfold stamp
  by_cases h1 : k < (track xs t).length
  · rw [List.getElem?_eq_getElem h1]
    by_cases h2 : j < (track xs t).length
    · rw [List.getElem?_eq_getElem h2]
      exact ((track_order xs t).rel_getElem_of_lt h1 h2 h).le
    · rw [List.getElem?_eq_none (by omega : (track xs t).length ≤ j)]
      have hm := (List.mem_filter.mp (List.getElem_mem h1)).1
      have hw : (track xs t)[k].2 < xs.length := by
        obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hm
        rw [← eq,List.getElem_zipIdx]
        simpa using hi
      exact hw.le
  · rw [List.getElem?_eq_none (by omega : (track xs t).length ≤ k),
        List.getElem?_eq_none (by omega : (track xs t).length ≤ j)]

theorem stamp_pos {k : Nat} {es : List (Effect L)} (h : (column xs t)[k]? = some es) :
    ((t,es),stamp xs t k) ∈ xs.zipIdx ∧ (track xs t)[k]? = some ((t,es),stamp xs t k) := by
  rw [← column_track, List.getElem?_map] at h
  obtain ⟨⟨⟨u,ys⟩,i⟩,hu,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hm,ht⟩ := List.mem_filter.mp (List.mem_of_getElem? hu)
  obtain rfl : u = t := of_decide_eq_true ht
  obtain rfl : ys = es := he
  unfold stamp
  rw [hu]
  exact ⟨hm,rfl⟩

theorem stage_at {k : Nat} {es : List (Effect L)} (h : ((t,es),k) ∈ xs.zipIdx) :
    ∃ j, (column xs t)[j]? = some es ∧ stamp xs t j = k := by
  have ht : ((t,es),k) ∈ track xs t := List.mem_filter.mpr ⟨h,by simp⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ht
  exact ⟨j,by rw [← column_track,List.getElem?_map,hj]; rfl,
    by rw [stamp,hj]; rfl⟩

/-- No two entries of one thread have the same position. -/
theorem same_pos {i j : Nat} {es ys : List (Effect L)}
    (hi : (column xs t)[i]? = some es) (hj : (column xs t)[j]? = some ys)
    (he : stamp xs t i = stamp xs t j) : i = j := by
  have hlt (i j : Nat) (l : List (Effect L)) (r : List (Effect L))
      (hi : (column xs t)[i]? = some l) (hj : (column xs t)[j]? = some r) (lt : i < j) :
      stamp xs t i < stamp xs t j := by
    obtain ⟨hi',hi''⟩ := List.getElem?_eq_some_iff.mp (stamp_pos xs t hi).2
    obtain ⟨hj',hj''⟩ := List.getElem?_eq_some_iff.mp (stamp_pos xs t hj).2
    have hh := (track_order xs t).rel_getElem_of_lt hi' hj' lt
    rw [hi'',hj''] at hh
    exact hh
  rcases lt_trichotomy i j with h | h | h
  · exact ((hlt _ _ _ _ hi hj h).ne he).elim
  · exact h
  · exact ((hlt _ _ _ _ hj hi h).ne he.symm).elim

/-- Replace every stage by a strictly ordered list of named accesses.
The rank must order accesses of different stages by their stamps. -/
theorem label {A : Type} (rank : A → Nat)
    (entries : T → Nat → List (A × Effect L))
    (erases : ∀ t k es, (column xs t)[k]? = some es → (entries t k).map Prod.snd = es)
    (within : ∀ t k es, (column xs t)[k]? = some es →
      (entries t k).Pairwise fun x y => rank x.1 < rank y.1)
    (across : ∀ t k es u j ys, (column xs t)[k]? = some es → (column xs u)[j]? = some ys →
      stamp xs t k < stamp xs u j →
      ∀ x ∈ entries t k, ∀ y ∈ entries u j, rank x.1 < rank y.1) :
    ∃ trace : List (A × Effect L), trace.map Prod.snd = events xs ∧
      (trace.Pairwise fun x y => rank x.1 < rank y.1) ∧
      ∀ x, x ∈ trace ↔ ∃ t k es, (column xs t)[k]? = some es ∧ x ∈ entries t k := by
  classical
  have pick (p : (T × List (Effect L)) × Nat) : ∃ j, p ∈ xs.zipIdx →
      (column xs p.1.1)[j]? = some p.1.2 ∧ stamp xs p.1.1 j = p.2 := by
    by_cases hp : p ∈ xs.zipIdx
    · obtain ⟨j,hj⟩ := stage_at xs p.1.1 (k := p.2) (es := p.1.2) hp
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose k hk using pick
  let f (p : (T × List (Effect L)) × Nat) := entries p.1.1 (k p)
  refine ⟨xs.zipIdx.flatMap f,?_,?_,?_⟩
  · rw [List.map_flatMap]
    conv => rhs; unfold events; rw [← List.zipIdx_map_fst 0 xs, List.flatMap_map]
    exact List.flatMap_congr (fun p hp => erases _ _ _ (hk p hp).1)
  · rw [List.pairwise_flatMap]
    refine ⟨fun p hp => within _ _ _ (hk p hp).1,?_⟩
    apply (zip_order xs).imp_of_mem
    intro p q hp hq lt
    exact across _ _ _ _ _ _ (hk p hp).1 (hk q hq).1
      (by rw [(hk p hp).2,(hk q hq).2]; exact lt)
  · intro x
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,hx⟩
      exact ⟨_,_,_,(hk p hp).1,hx⟩
    · rintro ⟨t,j,es,hj,hx⟩
      let p := ((t,es),stamp xs t j)
      have hp : p ∈ xs.zipIdx := (stamp_pos xs t hj).1
      have he : k p = j := same_pos xs t (hk p hp).1 hj (hk p hp).2
      exact ⟨p,hp,by unfold f; rw [he]; exact hx⟩

/-! ## Serving each listed thread once -/

variable (us : List T) (st : T → List (List (Effect L)))

def each := us.flatMap (fun u => atThread u (st u))

omit [DecidableEq T] in
theorem events_each : events (each us st) = us.flatMap (fun u => (st u).flatten) := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    rw [each,List.flatMap_cons,events_append,events_at,List.flatMap_cons]
    rw [each] at ih
    rw [ih]

theorem column_each (nd : us.Nodup) (t : T) :
    column (each us st) t = if t ∈ us then st t else [] := by
  induction us with
  | nil => simp [each,column]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [each,List.flatMap_cons,column_append,column_at]
    change _ ++ column (each xs st) t = _
    rw [ih ht]
    by_cases h : x = t
    · subst x; simp [hn]
    · simp [h,Ne.symm h]

end Timeline

end Lachesis.Exist
