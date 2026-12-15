import Proofs.FA4.Protocol.Shape

/-! # Thread and unit events of a labelled record -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {i k j : Nat} {a a' b : E}
  {r : StepOut Loc} {x : Ev Loc}

theorem At.find (ha : At f G t p k a) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) :
    ∃ j : Nat, ∃ x, (r.own[k]?).bind (·[j]?) = some x ∧ G.ev a = .own t (t,i) k x := by
  obtain ⟨i',x,hi',hp',ha⟩ := ha
  have := f.inj (List.getElem?_eq_some_iff.mp hr).1 hi' (hp.trans hp'.symm)
  subst i'
  obtain ⟨_,j,r',h,hr',he⟩ := hx.own_at ha
  cases h
  rw [hr] at hr'
  cases hr'
  exact ⟨j,x,he,ha⟩

theorem At.single (ha : At f G t p k a) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) (hk : r.own[k]? = some [x]) :
    G.ev a = .own t (t,i) k x := by
  obtain ⟨j,y,hj,he⟩ := ha.find hx hr hp
  rw [hk, Option.bind_some] at hj
  have : y ∈ [x] := List.mem_of_getElem? hj
  rw [List.mem_singleton] at this
  exact this ▸ he

theorem At.same_event (ha : At f G t p k a) (hb : At f G t p k b) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) (hk : r.own[k]? = some [x]) : a = b := by
  have he := ha.single hx hr hp hk
  have he' := hb.single hx hr hp hk
  obtain ⟨name,hinj,_,hn,_⟩ := hx
  have unique : ∀ e, G.ev e = .own t (t,i) k x → name e = .own t i k 0 := by
    intro e h
    obtain ⟨_,j,hij,hname,hat⟩ := Prog.own_name hn h
    cases hij
    simp only [ownAt,hr,Option.bind_some,hk] at hat
    cases j with
    | zero => exact hname
    | succ j => simp at hat
  exact hinj ((unique _ he).trans (unique _ he').symm)

/-- The two kinds of asynchronous records have one issue and one signal.
Inverting the event name also fixes the signal's unit index. -/
theorem unit_index (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : At f G t p 0 b)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) (hk : r.own[0]? = some [x])
    (hi : G.issueOf a = some b) (hm : G.mbUpdate a)
    {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) :
    ∃ j fp sc u ret v, name a = .unit t i 0 j ∧
      (r.unit[0]?).bind (·[j]?) = some ⟨fp, .rmw sc u ret v⟩ ∧
      (G.ev a = .unit b ⟨fp,.rmw sc u ret v⟩) ∧ ((∃ n tx, u = .mb n tx) ∨ u = .mbInc) := by
  cases he : G.ev a with
  | init | own => simp [Exec.issueOf,he] at hi
  | unit b' y =>
    simp only [Exec.issueOf,he,Option.some.injEq] at hi
    subst b'
    obtain ⟨t',i',idx,j,r',y',hnm,hr',hy,hiss,hmap⟩ := Prog.unit_name hn he
    have hb := ha.single hx hr hp hk
    obtain ⟨i'',idx',heq,hiss',hx'⟩ := Prog.own_name hn hb
    cases heq
    rw [hiss'] at hiss
    cases hiss
    rw [hr] at hr'
    cases hr'
    simp only [ownAt,hr,Option.bind_some,hk] at hx'
    obtain rfl : idx = 0 := by cases idx <;> simp_all
    obtain ⟨fp,op⟩ := y
    cases op <;> simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he] at hm
    obtain ⟨fp',op'⟩ := y'
    cases op' <;> simp [Op.mapR] at hmap
    rcases hmap with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨j,_,_,_,_,_,hnm,hy,rfl,hm⟩

end Lachesis.FA4.Protocol
