import Proofs.Kit.Realizable.Parking
import Proofs.Kit.Realizable.Uniform

/-!
# The active offers at a whole-record cut

Collect the operand choices independently of the meeting instance and
the memory. An extension of a few warps restricts this map of offers.
No instance of a participating warp changes under that restriction.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d}

structure Frontier (a : Cut ℓ d) where
  crew : Finset (Th ℓ)
  instr : Th ℓ → Instr Reg
  arg : Th ℓ → Nat
  present : ∀ t ∈ crew, Lane.Present a t (instr t) (arg t)
  ready : ∀ t ∈ crew, ∀ ins (M : Mem), M.Ok →
    Lane.Prepared d ((ℓ.prog d).env t) (a.s t) (instr t) (arg t) ins M

namespace Frontier

variable (F : Frontier a) {t u : Th ℓ}

noncomputable def lanes (t : Th ℓ) := (F.crew.filter fun u => a.slot u = a.slot t).toList

theorem nodup (t) : (F.lanes t).Nodup := Finset.nodup_toList _

theorem mem : u ∈ F.lanes t ↔ u ∈ F.crew ∧ a.slot u = a.slot t := by
  simp [lanes]

theorem self (ht : t ∈ F.crew) : t ∈ F.lanes t := F.mem.mpr ⟨ht,rfl⟩

theorem slot (t u) (hu : u ∈ F.lanes t) : a.slot u = a.slot t := (F.mem.mp hu).2

theorem size (t) : (F.lanes t).length ≤ ((ℓ.prog d).env t).peers := by
  rcases warp_lanes (F.nodup t) (F.slot t) with h | ⟨_,h,_⟩
  · exact h.le
  · exact h.ge

def Full (t : Th ℓ) := ((ℓ.prog d).env t).peers = (F.lanes t).length

theorem full (ht : F.Full t) :
    (∀ u, a.slot u = a.slot t → u ∈ F.lanes t) ∧
    (∃ v ∈ F.lanes t, ∀ u ∈ F.lanes t, ((ℓ.prog d).env u).leads = true ↔ u = v) ∧
    ((F.lanes t).map fun u => weight ((ℓ.prog d).env u)).sum = 32 := by
  rcases warp_lanes (F.nodup t) (F.slot t) with h | ⟨h,_,rest⟩
  · exact (h.ne ht.symm).elim
  · exact ⟨h,rest⟩

def offers (t : Th ℓ) : Option Offer :=
  if t ∈ F.crew then some ⟨(a.s t).pc,F.arg t⟩ else none

noncomputable def instanceAt (t : Th ℓ) := a.gather F.offers (a.slot t)

theorem offered (ht : t ∈ F.crew) :
    F.instanceAt t ((ℓ.prog d).env t).lane = some ⟨(a.s t).pc,F.arg t⟩ :=
  (a.gather_iff _).mpr ⟨t,rfl,rfl,ite_eq_left ht⟩

noncomputable def Good (t : Th ℓ) := Lane.Good a t (F.instr t) (F.arg t) (F.instanceAt t)

def duty (t : Th ℓ) := Lane.duty ((ℓ.prog d).env t) (a.s t) (F.arg t) (F.instr t)

theorem uniform (hc : Counts ℓ d) (ht : t ∈ F.crew) (hu : u ∈ F.crew)
    (eq : a.slot t = a.slot u) (yes : F.Good t) :
    F.Good u ∧ Lane.tick (F.instr t) = Lane.tick (F.instr u) ∧ F.duty t = F.duty u := by
  have h : F.instanceAt u = F.instanceAt t := congrArg (a.gather F.offers) eq.symm
  have ho := F.offered hu
  rw [h] at ho
  unfold Good
  rw [h]
  exact Lane.uniform hc eq (F.present _ ht) (F.present _ hu) (F.offered ht) ho yes

theorem posted (ht : t ∈ F.crew) {pre ys r z}
    (h : Lane.Made ((ℓ.prog d).env t) (a.s t) (F.arg t) (F.instanceAt t) pre ys r z) :
    Posted a F.offers t r z := by
  refine ⟨h.valid,fun l o y => ?_,h.failed⟩
  rw [h.meets,offers,ite_eq_left ht,Option.some.injEq]
  change l = a.slot t ∧ _ ↔ _
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

/-- A warp that fails its checks may stop at the meeting itself, even
when other lanes are absent. A returning warp needs every launched lane. -/
def Result (t : Th ℓ) (z : TState Reg) :=
  (z.fault ∧ z.pc = (a.s t).pc) ∨
    (F.Good t ∧ z.meets = (a.s t).meets + 1 ∧ z.clu = (a.s t).clu + Lane.tick (F.instr t))

def Served (t : Th ℓ) (ys : List (List Effect)) :=
  ∃ r z, Posted a F.offers t r z ∧ ys = stages r ∧ F.Result t z

theorem finish {P : Prop}
    (advance : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → P)
    (geo : Layout.Facts ℓ d) (hc : Counts ℓ d) {us : List (Th ℓ)}
    (nonempty : us ≠ []) (active : ∀ t ∈ us, t ∈ F.crew)
    (together : ∀ t ∈ us, ∀ u, a.slot t = a.slot u → u ∈ F.crew ∨ F.Good t → u ∈ us)
    (xs : Timeline (Th ℓ)) (scan : Scan d a.memory (Timeline.events xs))
    (credit : Cut.Credit ℓ ((Timeline.events xs).foldl Effect.advance a.memory))
    (served : ∀ t ∈ us, F.Served t (Timeline.column xs t))
    (out : ∀ t ∉ us, Timeline.column xs t = []) : P ∨ Faults ℓ d := by
  let offer (u : Th ℓ) : Option Offer := if u ∈ us then F.offers u else none
  have instance_eq (t) (ht : t ∈ us) : a.gather F.offers (a.slot t) = a.gather offer (a.slot t) := by
    funext q
    apply Option.eq_of_eq_some
    intro o
    rw [a.gather_iff,a.gather_iff]
    constructor
    · rintro ⟨u,h,hl,ho⟩
      have hu : u ∈ F.crew := by by_contra hn; simp [offers,hn] at ho
      exact ⟨u,h,hl,(ite_eq_left (together t ht u h.symm (.inl hu))).trans ho⟩
    · rintro ⟨u,h,hl,ho⟩
      unfold offer at ho
      split at ho
      · exact ⟨u,h,hl,ho⟩
      · contradiction
  have all (t) : ∃ r z, t ∈ us →
      Posted a offer t r z ∧ Timeline.column xs t = stages r ∧ F.Result t z := by
    by_cases ht : t ∈ us
    · obtain ⟨r,z,hp,he,hr⟩ := served t ht
      refine ⟨r,z,fun _ => ⟨⟨hp.valid,?_,hp.failed⟩,he,hr⟩⟩
      intro l o y
      rw [hp.meets]
      refine and_congr_right (fun eq => ?_)
      subst l
      rw [instance_eq t ht,show offer t = F.offers t from ite_eq_left ht]
    · exact ⟨⟨[],[]⟩,a.s t,fun h => (ht h).elim⟩
  choose r z h using all
  let w : Wave a := {
    group := us.toFinset
    recOf := r
    dest := z
    offers := offer
    xs := xs
    on := fun t ht => (h t (List.mem_toFinset.mp ht)).1
    off := fun t ht => ite_eq_right (mt List.mem_toFinset.mpr ht)
    frames := fun t ht => by rw [(h t (List.mem_toFinset.mp ht)).2.1]
    quiet := fun t ht => out t (mt List.mem_toFinset.mpr ht) }
  have whole : w.Whole := fun t ht => (h t (List.mem_toFinset.mp ht)).2.1
  have taken (t) (ht : t ∈ us) : w.state t = z t := ite_eq_left (List.mem_toFinset.mpr ht)
  have idle (t) (ht : t ∉ us) : w.state t = a.s t := ite_eq_right (mt List.mem_toFinset.mp ht)
  by_cases fault : ∃ t ∈ us, (z t).fault ∧ (z t).pc = (a.s t).pc
  · obtain ⟨t,ht,hf,he⟩ := fault
    right
    refine ⟨w.extended,(w.whole_answers scan whole).1,t,?_⟩
    change ¬Exited _ (w.state t) ∧ (w.state t).fault
    rw [taken _ ht]
    obtain ⟨_,line,_⟩ := (F.present t (active t ht)).active
    exact ⟨by unfold Exited; rw [he,line]; simp,hf⟩
  have good (t) (ht : t ∈ us) := ((h t ht).2.2).resolve_left fun hh => fault ⟨t,ht,hh⟩
  have cl : w.Clocks := by
    constructor
    · intro t u eq
      obtain ⟨he,hc'⟩ := a.sync eq
      by_cases ht : t ∈ us
      · have hu := together t ht u eq (.inr (good _ ht).1)
        have htick := (F.uniform hc (active _ ht) (active _ hu) eq (good _ ht).1).2.1
        rw [taken t ht,taken u hu,(good _ ht).2.1,(good _ ht).2.2,
          (good _ hu).2.1,(good _ hu).2.2,he,hc',htick]
        exact ⟨rfl,rfl⟩
      · have hu : u ∉ us := fun hy => ht (together u hy t eq.symm (.inr (good _ hy).1))
        rw [idle _ ht,idle _ hu]
        exact ⟨he,hc'⟩
    · intro t
      by_cases ht : t ∈ us
      · rw [taken _ ht,(good _ ht).2.1]; exact Nat.le_succ _
      · rw [idle _ ht]
    · intro t ht _ _ _ _ _ _
      have ht' := List.mem_toFinset.mp ht
      rw [taken _ ht',(good _ ht').2.1]
      exact Nat.lt_succ_self _
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil us nonempty
  obtain ⟨b,hb⟩ := w.advance geo scan whole cl credit
  exact .inl (advance w ⟨t,List.mem_toFinset.mpr ht⟩ b hb)

end Frontier

/-! ## A warp past its internal waits

Describe a lane by the tails it can still accept. The performed column
and the number of original stages to drop identify the same boundary,
whether the lane issued work before it met or not. -/

namespace Frontier

variable {F : Frontier a} {t : Th ℓ} {pre : List (List Effect)} {ys : List (List (Ev Loc))}

/-- The remaining tail can be appended to the stages already scanned. -/
def After (F : Frontier a) (t : Th ℓ) (pre : List (List Effect)) (ys : List (List (Ev Loc))) :=
  ∃ r z, Posted a F.offers t r z ∧ stages r = pre ++ Lane.rows ys ∧
    r.own.drop pre.length = ys ∧ F.Result t z

theorem After.served (h : F.After t pre ys) : F.Served t (pre ++ Lane.rows ys) := by
  obtain ⟨r,z,hp,he,_,hr⟩ := h
  exact ⟨r,z,hp,he.symm,hr⟩

theorem After.park {k : Nat} {N : Mem} {R : Set Loc}
    (h : F.After t pre ys)
    (stall : ∀ L : Mem, L.Ok → Retains R N L → Stalled d L ⟨ys,[]⟩ k) :
    let col := pre ++ (Lane.rows ys).take k
    ∃ r z, Posted a F.offers t r z ∧ col <+: stages r ∧
      ∀ L : Mem, L.Ok → Retains R N L → Stalled d L r col.length := by
  obtain ⟨r,z,hp,he,hd,_⟩ := h
  refine ⟨r,z,hp,?_,?_⟩
  · rw [he]
    exact ⟨(Lane.rows ys).drop k,by simp [List.append_assoc]⟩
  · intro L hL ret
    obtain ⟨b,v,hb,hst⟩ := stall L hL ret
    change ys[k]? = _ at hb
    have lt := (List.getElem?_eq_some_iff.mp hb).1
    refine ⟨b,v,?_,hst⟩
    rw [List.length_append,List.length_take,Lane.rows,List.length_map,Nat.min_eq_left lt.le,
      ← List.getElem?_drop,hd,hb]

def Synced (F : Frontier a) (us : List (Th ℓ)) (M : Mem) :=
  ∃ xs : Timeline (Th ℓ),
    let N := (Timeline.events xs).foldl Effect.advance M
    Scan d M (Timeline.events xs) ∧ N.Ok ∧
    (∀ l, ¬Cell l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l) ∧
    (∀ u ∈ us, (N (a.slot u)).2 = .arrived ((ℓ.prog d).env u).peers ∧
      Lane.Tail d ((ℓ.prog d).env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) ∧
    (∀ u ∉ us, Timeline.column xs u = [])

end Frontier

end Lachesis.Realizable
