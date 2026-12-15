import Proofs.Kit.Realizable.Front.Layout
import Proofs.Kit.Kit

/-!
# The inverse of an address lookup

A successful lookup reveals either an allocation offset, a declared
variable offset or a Tensor Memory cell. An equal location in the same
window determines the address. On shared memory it also determines the
CTA and the byte address across shared, cluster and generic spellings.
-/

namespace Lachesis.Realizable.Layout

open Front

/-- What lookup needs from the layout, including at dynamic shared size. -/
structure Placed (V : Vars) : Prop where
  base : ∀ v ∈ V.vars, ∀ u ∈ V.vars, v.name = u.name → v.space = u.space → v.base = u.base
  aligned : ∀ v ∈ V.vars, ∀ k, k = 4 ∨ k = 8 → v.align % k = 0 → v.base % k = 0

variable {ℓ : KLaunch} {d : KDecoded} {c t n al : Nat} {w : Win} {l : Loc}

/-- The inputs to the operand lemmas. Only a tensor copy needs the map bound. The lookups below are inverted for one
CTA a cluster, unpaired (`KDecoded.cluster`, `KDecoded.paired`). -/
structure Facts (ℓ : KLaunch) (d : KDecoded) : Prop extends Placed (d.vars ℓ.dyn) where
  elements : Elements ℓ
  cluster : d.cluster = (1, 1, 1)
  paired : d.paired = false

/-- Shared matrix addresses in a CTA do not depend on the requesting lane. -/
theorem matrix_tid {c' u : Nat} (n : Nat) (ins : Offers) (ct : c = c') :
    (ℓ.env d c t).matrixOk n ins = (ℓ.env d c' u).matrixOk n ins := by
  have loc (al m) : (ℓ.env d c t).locate (.sp .shared) al m =
      (ℓ.env d c' u).locate (.sp .shared) al m := by
    simp only [KLaunch.env,Front.threadEnv,KLaunch.locate,Vars.locateIn,ct]
    rw [Vars.locate_shared_tid _ _ t u]
  simp only [Env.matrixOk,Env.bytes,loc]

private theorem varInfo {V : Vars} {sp : Space} (h : V.locate c t sp al n = some l) :
    ∃ v ∈ V.vars, v.space = sp ∧ v.align % al = 0 ∧ ∃ i, i % al = 0 ∧ n = v.base + i ∧
      l = .byte v.name (match v.space with
        | .local => some (c,some t) | .shared => some (c,none) | _ => none) i := by
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hm,hs⟩ := List.mem_filter.mp hv
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    exact ⟨v,hm,eq_of_beq hs,hh.1.2,n-v.base,hh.2,by omega,(Option.some.inj h).symm⟩
  · cases h

/-- Undo the launch's placement of a byte. The only extra offsets
in this statement are the generic bases. -/
private theorem locateInfo (h1 : d.cluster = (1, 1, 1)) (h : (ℓ.env d c t).locate w al n = some l) :
    (w = .sp .tmem ∧ l = .cell c (n / 65536) (n % 65536)) ∨
    (w ≠ .sp .tmem ∧ (ℓ.allocLoc al n = some l ∨ ∃ v ∈ (d.vars ℓ.dyn).vars,
      (w = .sp v.space ∨ w = .cluster ∧ v.space = .shared ∨
        w = .generic ∧ v.space ∈ [Space.global, .shared, .local]) ∧
      v.align % al = 0 ∧ ∃ i, i % al = 0 ∧
        n = v.base + i + (if w = .generic then
          if v.space = .shared then sharedGeneric else if v.space = .local then localGeneric else 0 else 0) ∧
        l = .byte v.name (match v.space with
          | .local => some (c,some t) | .shared => some (c,none) | _ => none) i)) := by
  let V := d.vars ℓ.dyn
  change ℓ.locate d c t w al n = some l at h
  cases w with
  | generic =>
    refine .inr ⟨by decide,?_⟩
    simp only [KLaunch.locate,KLaunch.clusters,h1] at h
    cases hv : V.locateIn ⟨ℓ.grid, (1, 1, 1)⟩ c t .generic al n with
    | none => left; rw [show (d.vars ℓ.dyn).locateIn ⟨ℓ.grid, (1, 1, 1)⟩ c t .generic al n = none from hv] at h; exact h
    | some z =>
      rw [show (d.vars ℓ.dyn).locateIn ⟨ℓ.grid, (1, 1, 1)⟩ c t .generic al n = some z from hv] at h
      obtain rfl := Option.some.inj h
      right
      simp only [Vars.locateIn_generic,PTX.vol,Nat.mul_one,Nat.one_mul] at hv
      split at hv
      · rename_i ha
        rw [Nat.div_eq_of_lt ha.2,Clusters.cta_one,Nat.mod_eq_of_lt ha.2] at hv
        obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo hv
        exact ⟨v,hm,.inr (.inr ⟨rfl,by simp [hs]⟩),hv,i,hi,by simp only [hs,↓reduceIte]; omega,hl⟩
      split at hv
      · obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo hv
        refine ⟨v,hm,.inr (.inr ⟨rfl,by simp [hs]⟩),hv,i,hi,?_,hl⟩
        simp only [hs,reduceCtorEq,↓reduceIte]
        omega
      · obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo hv
        exact ⟨v,hm,.inr (.inr ⟨rfl,by simp [hs]⟩),hv,i,hi,by simpa [hs] using he,hl⟩
  | cluster =>
    simp only [KLaunch.locate,KLaunch.clusters,h1,Vars.locateIn,PTX.vol,Nat.mul_one] at h
    split at h
    · rename_i ha
      have hz : n / PTX.ctaSharedWindow = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
      rw [hz,Clusters.cta_one,Nat.mod_eq_of_lt (Nat.div_eq_zero_iff_lt (by decide) |>.mp hz)] at h
      obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo h
      exact .inr ⟨by decide,.inr ⟨v,hm,.inr (.inl ⟨rfl,hs⟩),hv,i,hi,by simpa using he,hl⟩⟩
    · cases h
  | sp sp =>
    cases sp with
    | tmem =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      split at h
      · exact .inl ⟨rfl,(Option.some.inj h).symm⟩
      · cases h
    | shared =>
      simp only [KLaunch.locate,KLaunch.clusters,h1,Vars.locateIn,Clusters.rank_one] at h
      split at h
      · rename_i hz
        rw [Nat.mod_eq_of_lt (Nat.div_eq_zero_iff_lt (by decide) |>.mp hz)] at h
        obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo h
        exact .inr ⟨by decide,.inr ⟨v,hm,.inl (congrArg Win.sp hs.symm),hv,i,hi,by simpa using he,hl⟩⟩
      · cases h
    | global =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      split at h
      · rename_i z hz
        obtain rfl := Option.some.inj h
        obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo hz
        exact .inr ⟨by decide,.inr ⟨v,hm,.inl (congrArg Win.sp hs.symm),hv,i,hi,by simpa using he,hl⟩⟩
      · exact .inr ⟨by decide,.inl h⟩
    | param | «local» | res =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      obtain ⟨v,hm,hs,hv,i,hi,he,hl⟩ := varInfo h
      exact .inr ⟨by decide,.inr ⟨v,hm,.inl (congrArg Win.sp hs.symm),hv,i,hi,by simpa using he,hl⟩⟩

/-- A lookup reaches a cell through the Tensor Memory window and a byte through any other, at any cluster size. -/
theorem locate (h : (ℓ.env d c t).locate w al n = some l) : Data w l := by
  have byte {c' t' : Nat} {sp : Space} {al' n' : Nat} (h : (d.vars ℓ.dyn).locate c' t' sp al' n' = some l) :
      Byte l := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := varInfo h
    exact ⟨_,rfl⟩
  have var {w' : Win} (hw : w' ≠ .sp .tmem) (h : (d.vars ℓ.dyn).locateIn (ℓ.clusters d) c t w' al n = some l) :
      Byte l := by
    by_cases hg : w' = .generic
    · subst hg
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact byte h
    unfold Vars.locateIn at h
    split at h
    all_goals first
      | exact absurd rfl hg
      | exact absurd rfl hw
      | exact byte h
      | (split_ifs at h; exact byte h)
  change ℓ.locate d c t w al n = some l at h
  unfold Data
  split_ifs with hw
  · subst hw
    simp only [KLaunch.locate,Vars.locateIn] at h
    split at h
    · exact ⟨_,_,_,(Option.some.inj h).symm⟩
    · cases h
  · unfold KLaunch.locate at h
    split at h
    all_goals first
      | exact var hw h
      | (split at h
         · rename_i hl
           obtain rfl := Option.some.inj h
           exact var hw hl
         · obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h
           exact ⟨none,rfl⟩)

variable (placed : Facts ℓ d)

include placed in
theorem locate_inj {m : Nat} (h : (ℓ.env d c t).locate w 1 n = some l)
    (h' : (ℓ.env d c t).locate w 1 m = some l) : n = m := by
  rcases locateInfo placed.cluster h with ⟨hw,hn⟩ | ⟨hw,hn⟩ <;>
    rcases locateInfo placed.cluster h' with ⟨hw',hm⟩ | ⟨hw',hm⟩
  · have ⟨_,he,he'⟩ := Loc.cell.inj (hn.symm.trans hm)
    omega
  · exact (hw' hw).elim
  · exact (hw hw').elim
  rcases hn with hn | ⟨v,hv,sw,_,i,_,he,rfl⟩ <;>
    rcases hm with hm | ⟨u,hu,sw',_,j,_,he',e⟩
  · exact allocLoc_inj hn hm
  · obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hn
    cases e
  · obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte hm
    cases e
  · have ⟨hname,hplace,rfl⟩ := Loc.byte.inj e
    have hsp : v.space = u.space := by
      rcases sw with h | ⟨h,hv'⟩ | ⟨h,hv'⟩ <;> subst w <;> simp only [Win.sp.injEq,reduceCtorEq,
        false_and,true_and,false_or,or_false] at sw'
      · exact sw'
      · exact hv'.trans sw'.symm
      · rcases List.mem_cons.mp hv' with h | h
        · rw [h] at hplace ⊢
          rcases List.mem_cons.mp sw' with h' | h'
          · exact h'.symm
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
            rcases h' with h' | h' <;> rw [h'] at hplace <;> cases hplace
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at sw'
          rcases h with h | h <;> rcases sw' with h'|h'|h' <;>
            rw [h,h'] at hplace ⊢ <;> cases hplace
    rw [placed.base _ hv _ hu hname hsp,hsp] at he
    exact he.trans he'.symm

include placed in
private theorem locate_aligned {k : Nat} (hk : k = 4 ∨ k = 8) (hw : w ≠ .sp .tmem)
    (h : (ℓ.env d c t).locate w k n = some l) : n % k = 0 := by
  rcases locateInfo placed.cluster h with ⟨he,_⟩ | ⟨_,ha | ⟨v,hv,_,ha,i,hi,he,_⟩⟩
  · exact (hw he).elim
  · unfold KLaunch.allocLoc at ha
    split at ha
    · assumption
    · cases ha
  · have hb := placed.aligned _ hv _ hk ha
    rw [he]
    split_ifs <;> rcases hk with rfl|rfl <;> (try simp only [localGeneric,sharedGeneric,Nat.reducePow]) <;> omega

private theorem sharedInfo (h1 : d.cluster = (1, 1, 1)) (h : (ℓ.env d c t).locate (.sp .shared) 1 n = some l) :
    n < PTX.ctaSharedWindow ∧ (d.vars ℓ.dyn).locate c t .shared 1 n = some l := by
  simp only [KLaunch.env,Front.threadEnv,KLaunch.locate,KLaunch.clusters,h1,Clusters.rank_one,Vars.locateIn,Nat.mod_one] at h
  split at h
  · rename_i hz
    have hl := (Nat.div_eq_zero_iff_lt (by decide)).mp hz
    exact ⟨hl,by rwa [Nat.mod_eq_of_lt hl] at h⟩
  · cases h

include placed in
private theorem sharedOverlap {c' t' m : Nat}
    (hs : (ℓ.env d c t).locate (.sp .shared) 1 n = some l)
    (hw : (ℓ.env d c' t').locate w 1 m = some l) :
    c = c' ∧ (w = .sp .shared ∨ w = .cluster ∨ w = .generic) ∧
      m = n + if w = .generic then sharedGeneric else 0 := by
  obtain ⟨v,hv,hsp,_,i,_,he,rfl⟩ := varInfo (sharedInfo placed.cluster hs).2
  rw [hsp] at hw
  rcases locateInfo placed.cluster hw with ⟨_,h⟩ | ⟨_,ha | ⟨u,hu,hwin,_,j,_,he',h⟩⟩
  · cases h
  · obtain ⟨_,_,_,_,_,h⟩ := allocLoc_byte ha
    cases h
  · have ⟨hname,hplace,hij⟩ := Loc.byte.inj h
    have hsp' : u.space = .shared := by
      cases hu : u.space <;> rw [hu] at hplace <;> cases hplace
    rw [hsp'] at hplace hwin he'
    have hcta := congrArg Prod.fst (Option.some.inj hplace)
    rw [placed.base _ hu _ hv hname.symm (hsp'.trans hsp.symm),← hij,← he] at he'
    refine ⟨hcta,hwin.imp_right (fun h => h.imp And.left And.left),?_⟩
    simpa using he'

private theorem sharedSame {t' : Nat} (h1 : d.cluster = (1, 1, 1))
    (hs : (ℓ.env d c t).locate (.sp .shared) 1 n = some l)
    (hw : w = .sp .shared ∨ w = .cluster ∨ w = .generic) :
    (ℓ.env d c t').locate w 1 ((if w = .generic then sharedGeneric else 0) + n) = some l := by
  have ⟨hn,hv⟩ := sharedInfo h1 hs
  rw [Vars.locate_shared_tid _ c t t'] at hv
  have hz := Nat.div_eq_of_lt hn
  rcases hw with rfl|rfl|rfl
  · simp [KLaunch.env,Front.threadEnv,KLaunch.locate,KLaunch.clusters,h1,Clusters.rank_one,Vars.locateIn,Nat.mod_one,hz,Nat.mod_eq_of_lt hn,hv]
  · simp [KLaunch.env,Front.threadEnv,KLaunch.locate,KLaunch.clusters,h1,Clusters.rank_one,Vars.locateIn,Nat.mod_one,hz,Nat.mod_eq_of_lt hn,hv]
  · simp [KLaunch.env,Front.threadEnv,KLaunch.locate,KLaunch.clusters,h1,Clusters.rank_one,Vars.locateIn_generic,Nat.mod_one,hz,Nat.mod_eq_of_lt hn,hv,hn]

variable {k m c' t' : Nat} {ls us : List Loc}

private theorem bytesInfo (h : (ℓ.env d c t).bytes w k k n = some ls) :
    (∃ z, (ℓ.env d c t).locate w k n = some z) ∧
    ∀ l, l ∈ ls ↔ ∃ i < k, (ℓ.env d c t).locate w 1 (n + i) = some l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨u,hg,hs⟩ := h
  refine ⟨Option.isSome_iff_exists.mp ((Option.guard_eq_some' u).mp hg),fun l => ⟨?_,?_⟩⟩
  · intro hl
    obtain ⟨i,hi,hs⟩ := mapM_mem hs l hl
    exact ⟨i,List.mem_range.mp hi,hs⟩
  · rintro ⟨i,hi,hl⟩
    apply List.mem_of_getElem? (i := i)
    rw [← (mapM_getElem? hs).2 i,List.getElem?_range hi]
    exact hl

include placed in
/-- Once the CAS touches a shared mbarrier byte, the aligned 4- or
8-byte access lies wholly inside the same eight-byte query. -/
theorem Facts.inside (hs : (ℓ.env d c t).bytes (.sp .shared) 8 8 n = some ls)
    (hc : (ℓ.env d c' t').bytes w k k m = some us) (hk : k = 4 ∨ k = 8) :
    ∀ l ∈ ls, l ∈ us → ∀ z ∈ us, z ∈ ls := by
  intro l hl hl' z hz
  obtain ⟨⟨_,ha⟩,hls⟩ := bytesInfo hs
  obtain ⟨⟨_,hb⟩,hus⟩ := bytesInfo hc
  obtain ⟨i,hi,hsi⟩ := (hls _).mp hl
  obtain ⟨j,hj,hcj⟩ := (hus _).mp hl'
  obtain ⟨j',hj',hcj'⟩ := (hus _).mp hz
  obtain ⟨rfl,hw,he⟩ := sharedOverlap placed hsi hcj
  have hn := locate_aligned placed (.inr rfl) (by decide) ha
  have hm := locate_aligned placed hk (by rcases hw with rfl|rfl|rfl <;> decide) hb
  let off := if w = .generic then sharedGeneric else 0
  obtain ⟨r,hr,he'⟩ : ∃ r < 8, m + j' = off + (n + r) := by
    refine ⟨m + j' - (n + off),?_⟩
    unfold off
    rcases hk with rfl|rfl <;> split_ifs at * <;> (try simp only [sharedGeneric,Nat.reducePow] at *) <;> omega
  have len : ls.length = 8 := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,hl⟩ := hs
    exact (mapM_getElem? hl).1.trans List.length_range
  let b := ls[r]'(len ▸ hr)
  have hbr : (ℓ.env d c t).locate (.sp .shared) 1 (n + r) = some b := by
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,hl⟩ := hs
    have heq := (mapM_getElem? hl).2 r
    rw [List.getElem?_range hr,List.getElem?_eq_getElem (show r < ls.length by omega)] at heq
    exact heq
  rw [he',sharedSame placed.cluster hbr hw] at hcj'
  exact Option.some.inj hcj' ▸ List.getElem_mem _

end Lachesis.Realizable.Layout
