import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Realizable.Front.LayoutTile
import Mathlib.Data.Nat.ModEq

/-!
# From addresses to footprints

One injective lookup suffices for scalar and vector operands, shaped
copies, tensor rows and matrices. Width alone suffices for each MMA
source, so shared descriptors need no injectivity argument.
-/

namespace Lachesis.Realizable.Layout

open Front

private theorem mapped {α : Type} {xs : List α} {ls : List Loc} {f : α → Option Loc}
    {p : α → Nat} {w : Win}
    (h : xs.mapM f = some ls) (nd : (xs.map p).Nodup)
    (inj : ∀ x y z, f x = some z → f y = some z → p x = p y)
    (data : ∀ x z, f x = some z → Data w z) :
    ls.Nodup ∧ ls.length = xs.length ∧ ∀ z ∈ ls, Data w z := by
  have ⟨len,atIdx⟩ := mapM_getElem? h
  refine ⟨?_,len,?_⟩
  · refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj he
    have ai := (atIdx i).trans (List.getElem?_eq_getElem hi)
    have aj := (atIdx j).trans (List.getElem?_eq_getElem hj)
    obtain ⟨x,hx,h1⟩ := Option.bind_eq_some_iff.mp ai
    obtain ⟨y,hy,h2⟩ := Option.bind_eq_some_iff.mp aj
    rw [he] at h1
    apply nd.eq_of_getElem?_eq (by rw [List.length_map,← len]; exact hi)
    rw [List.getElem?_map,List.getElem?_map,hx,hy,Option.map_some,Option.map_some,inj _ _ _ h1 h2]
  · intro z hz
    obtain ⟨x,_,hx⟩ := mapM_mem h _ hz
    exact data x z hx

private theorem flatten_mapM {α β γ : Type} {xs : List α} {f : α → List β} {g : β → Option γ} :
    (xs.mapM fun x => (f x).mapM g).map List.flatten = (xs.flatMap f).mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.flatMap_cons,List.mapM_append,← ih]
    cases (f x).mapM g <;> cases xs.mapM (fun x => (f x).mapM g) <;> rfl

private theorem flatMapM_info {α β : Type} {xs : List α} {ys : List β} {f : α → Option (List β)}
    {P : β → Prop} {n : Nat} (h : xs.flatMapM f = some ys)
    (hf : ∀ x ∈ xs, ∀ zs, f x = some zs → zs.length = n ∧ ∀ z ∈ zs, P z) :
    ys.length = n * xs.length ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Option.some.inj h
    subst ys; simp
  | cons x xs ih =>
    simp only [List.flatMapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨la,ma⟩ := hf x List.mem_cons_self a ha
    obtain ⟨lb,mb⟩ := ih hb (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    exact ⟨by rw [List.length_append,la,lb,List.length_cons,Nat.mul_succ,Nat.add_comm],
      fun y hy => (List.mem_append.mp hy).elim (ma y) (mb y)⟩

variable {ℓ : KLaunch} {d : KDecoded} {c t al k m n : Nat} {w : Win} {ls : List Loc}
    (placed : Facts ℓ d)

include placed in
private theorem range (h : (List.range k).mapM (fun j => (ℓ.env d c t).locate w 1 (n + j)) = some ls) :
    ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Data w l := by
  have e := mapped (p := id) h (by simpa using (List.nodup_range (n := k)))
    (fun _ _ _ h1 h2 => Nat.add_left_cancel (locate_inj placed h1 h2)) (fun _ _ h => locate h)
  rwa [List.length_range] at e

include placed in
theorem Facts.bytes (h : (ℓ.env d c t).bytes w al k n = some ls) :
    ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Data w l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  exact range placed h

include placed in
theorem Facts.elems {fps} (h : (ℓ.env d c t).elems w k m n = some fps) :
    fps.length = m ∧ ∀ fp ∈ fps, fp.Nodup ∧ fp.length = k ∧ ∀ l ∈ fp, Data w l := by
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  refine ⟨(mapM_getElem? hs).1.trans List.length_range,?_⟩
  intro fp hfp
  obtain ⟨i,_,h⟩ := mapM_mem hs fp hfp
  exact range placed h

private theorem dest (h1 : d.cluster = (1, 1, 1)) {dw ad cm} (hd : (w,ad) ∈ (ℓ.env d c t).dests dw cm)
    {i j} (hi : ad i = some j) : j = i := by
  cases cm with
  | none =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hd)
    exact (Option.some.inj hi).symm
  | some m =>
    obtain ⟨r,_,he⟩ := List.mem_map.mp hd
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,KLaunch.env,Front.threadEnv,h1,mapaOf] at hi
    obtain ⟨_,_,hi⟩ := hi
    split at hi
    · rename_i ha
      have hr : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha.2)
      have hz : i / PTX.ctaSharedWindow = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha.1)
      rw [hr,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt (by decide)).mp hz)] at hi
      exact (Option.some.inj hi).symm
    · cases hi

theorem Facts.bulk (geo : Facts ℓ d) {s dw sw dst src sz ps ad cm} {xs : List (Option Nat × Nat)}
    (hc : (ℓ.env d c t).copies s dw sw dst src sz = some ps)
    (hd : (w, ad) ∈ (ℓ.env d c t).dests dw cm) (hx : xs.Sublist ps)
    (h : (xs.mapM fun p => do (ℓ.env d c t).locate w 1 (← ad p.2)) = some ls) :
    ls.Nodup ∧ ls.length = xs.length ∧ ∀ l ∈ ls, Data w l := by
  have inv (x : Option Nat × Nat) (z : Loc)
      (h : (do (ℓ.env d c t).locate w 1 (← ad x.2)) = some z) :
      (ℓ.env d c t).locate w 1 x.2 = some z := by
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    rwa [dest geo.cluster hd hj] at h
  exact mapped h ((copies geo.elements hc).sublist (hx.map Prod.snd))
    (fun a b z ha hb => locate_inj geo (inv _ _ ha) (inv _ _ hb))
    (fun a z ha => locate (inv _ _ ha))

private theorem all_data {xs : List Nat} (h : xs.mapM ((ℓ.env d c t).locate w 1) = some ls) :
    ∀ l ∈ ls, Data w l := by
  intro l hl
  obtain ⟨a,_,h⟩ := mapM_mem h l hl
  exact locate h

private theorem mmaLookup {x : Mma} (h : (ℓ.env d c t).mmaCells x = some ls) :
    (x.rows.flatMap fun r => (List.range x.n).map (tmemAt x.d (x.dRow r))).mapM
      ((ℓ.env d c t).locate (.sp .tmem) 1) = some ls := by
  simp only [Env.mmaCells,Option.bind_eq_bind,Option.bind_fun_some] at h
  rw [← flatten_mapM]
  simp only [List.mapM_map]
  exact h

include placed in
private theorem cells {rs : List Nat} {f : Nat → Nat} {a : Nat} (nd : rs.Nodup)
    (bd : ∀ r ∈ rs, f r < 128) (inj : Function.Injective f) (hn : n ≤ 512)
    (h : (rs.flatMap fun r => (List.range n).map (tmemAt a (f r))).mapM
      ((ℓ.env d c t).locate (.sp .tmem) 1) = some ls) :
    ls.Nodup ∧ ls.length = rs.length * n ∧ ∀ l ∈ ls, Data (.sp .tmem) l := by
  have unique : (rs.flatMap fun r => (List.range n).map (tmemAt a (f r))).Nodup := by
    apply grid nd List.nodup_range
    intro r hr i hi s hs j hj he
    have h1 := bd _ hr
    have h2 := bd _ hs
    rw [List.mem_range] at hi hj
    have e := not_not.mp he
    simp only [tmemAt,Nat.add_assoc] at e
    have hmod := Nat.ModEq.add_left_cancel' a (n := 2 ^ 32)
      (a := 2 ^ 16 * f r + i) (b := 2 ^ 16 * f s + j) e
    simp only [Nat.ModEq,Nat.reducePow] at hmod
    exact ⟨inj (by omega),by omega⟩
  have hh := mapped (p := id) h (by simpa using unique)
    (fun _ _ _ ha hb => locate_inj placed ha hb) (fun _ _ h => locate h)
  have len (xs : List Nat) :
      (xs.flatMap fun r => (List.range n).map (tmemAt a (f r))).length = xs.length * n := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  rwa [len] at hh

theorem units_bound {x k} (h : nUnits x = some k) : 0 < k ∧ 32 * k ≤ 512 := by
  unfold nUnits unitCols at h
  split at h
  · rename_i hx
    simp at hx
    obtain rfl := Option.some.inj h
    omega
  · cases h

include placed in
theorem Facts.span {a} (h : (ℓ.env d c t).span a m n = some ls) (hm : m ≤ 128) (hn : n ≤ 512) :
    ls.Nodup ∧ ls.length = m * n ∧ ∀ l ∈ ls, Data (.sp .tmem) l := by
  have hr : ∀ r ∈ List.range m, id r < 128 := fun _ hr => lt_of_lt_of_le (List.mem_range.mp hr) hm
  have he := cells placed List.nodup_range hr Function.injective_id hn h
  rwa [List.length_range] at he

include placed in
theorem Facts.mmaCells {x} (h : (ℓ.env d c t).mmaCells x = some ls) (ho : x.ok) :
    ls.Nodup ∧ ls.length = x.rows.length * x.n ∧ ∀ l ∈ ls, Data (.sp .tmem) l := by
  simp only [Mma.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ho
  have hm : x.m = 64 ∨ x.m = 128 := by simpa using ho.1.1.1.1.1.1.2
  have hn : x.n ≤ 256 := ho.1.1.1.1.2
  refine cells placed (List.nodup_range.filter _) ?_ ?_ (by omega) (mmaLookup h)
  · intro r hr
    have := List.mem_range.mp (List.mem_filter.mp hr).1
    simp only [Mma.dRow,beq_iff_eq]
    split <;> omega
  · intro i j he
    simp only [Mma.dRow] at he
    split_ifs at he <;> omega

theorem tcCells {sh a h} (e : (ℓ.env d c t).tcCells sh n a h = some ls) :
    ls.length = n ∧ ∀ l ∈ ls, Data (.sp .tmem) l := by
  unfold Env.tcCells at e
  refine ⟨(mapM_getElem? e).1.trans List.length_range,fun l hl => ?_⟩
  obtain ⟨i,_,hi⟩ := mapM_mem e l hl
  dsimp only at hi
  split at hi
  · exact locate hi
  · cases hi

include placed in
theorem Facts.matrixCells {tr i fps} (e : (ℓ.env d c t).matrixCells tr n i = some fps) :
    fps.length = 2 * n ∧ ∀ fp ∈ fps, fp.Nodup ∧ fp.length = 2 ∧ ∀ l ∈ fp, Data (.sp .shared) l := by
  unfold Env.matrixCells at e
  suffices fps.length = 2 * (List.range n).length ∧
      ∀ fp ∈ fps, fp.Nodup ∧ fp.length = 2 ∧ ∀ l ∈ fp, Data (.sp .shared) l by
    rwa [List.length_range] at this
  refine flatMapM_info e ?_
  intro m hm zs hz
  refine ⟨(mapM_getElem? hz).1.trans List.length_finRange,fun fp hfp => ?_⟩
  obtain ⟨j,_,hj⟩ := mapM_mem hz _ hfp
  dsimp only at hj
  split at hj
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hj
    exact placed.bytes h
  · cases hj

theorem mmaReads {x rs} (e : (ℓ.env d c t).mmaReads x = some rs) :
    ∀ p ∈ rs, ∃ w, ∀ l ∈ p.1, Data w l := by
  simp only [Env.mmaReads,List.getElem?_cons_zero,List.length_singleton,Side.own,
    List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    mapM_some_self,Option.bind_fun_some] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rest⟩ := e
    have h1 : ∃ w, ∀ l ∈ a.1, Data w l := by
      obtain ⟨_,hma,rfl⟩ := Option.map_eq_some_iff.mp ha
      first
      | exact ⟨_,all_data hma⟩
      | obtain ⟨_,_,ha⟩ := Option.bind_eq_some_iff.mp hma
        exact ⟨_,all_data ha⟩
    have h2 : ∃ w, ∀ l ∈ b.1, Data w l := by
      obtain ⟨_,hmb,rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨_,_,hb⟩ := Option.bind_eq_some_iff.mp hmb
      exact ⟨_,all_data hb⟩
    obtain ⟨cs,hcs,rfl⟩ := rest
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact h1
      · obtain rfl := List.mem_singleton.mp h
        exact h2
    · first
      | exact (List.not_mem_nil h).elim
      | obtain ⟨_,hm,hcs⟩ := Option.map_eq_some_iff.mp hcs
        split at hcs
        · subst cs; cases h
        · subst cs
          obtain rfl := List.mem_singleton.mp h
          exact ⟨_,all_data (mmaLookup hm)⟩

end Lachesis.Realizable.Layout
