import Proofs.FA4.Protocol.Emission
import Proofs.FA4.Protocol.Rank

/-! # The contributing event and its issuer -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p p' : Point} {s s' : Site} {i b j : Nat} {a a' q : E} {r : StepOut Loc}

/-- The record of a thread event or of a unit's issuing event. -/
def AtRecord (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (a : E) : Prop :=
  ∃ e k, At f G t p k e ∧ (a = e ∨ G.issueOf a = some e)

theorem AtRecord.unique (h : AtRecord f G t p a) (h' : AtRecord f G t' p' a) :
    t = t' ∧ p = p' := by
  obtain ⟨e,k,he,ha⟩ := h
  obtain ⟨e',k',he',ha'⟩ := h'
  have heq : e = e' := by
    rcases ha with rfl|ha <;> rcases ha' with h|h
    · exact h
    · obtain ⟨_,_,_,_,he⟩ := he
      simp [Exec.issueOf,he] at h
    · obtain ⟨_,_,_,_,he'⟩ := he'
      simp [Exec.issueOf,h,he'] at ha
    · exact Option.some.inj (ha.symm.trans h)
  subst e'
  exact ⟨(he.unique he').1,(he.unique he').2.1⟩

theorem SendAt.atRecord (h : SendAt f G t p s a) : AtRecord f G t p a := by
  cases s <;> first
    | exact ⟨a,_,h,.inl rfl⟩
    | obtain ⟨e,he,hi,_⟩ := h; exact ⟨e,0,he,.inr hi⟩

/-- On a bulk load the signal is entry 2 of the unit, after its read and
copy. A commit has just the signal. -/
def UniqueSignal (r : StepOut Loc) (j : Nat) (fp : List Loc) (u : Upd) : Prop :=
  ∀ (n : Nat) fp' sc u' ret v,
    (r.unit[0]?).bind (·[n]?) = some ⟨fp', .rmw sc u' ret v⟩ →
    ((∃ x tx, u' = .mb x tx) ∨ u' = .mbInc) →
    n = j ∧ fp' = fp ∧ sc = .strong (.relaxed,.release) .cluster ∧ u' = u ∧ ret = none

private theorem other {fp : List Loc} {sc : Strength (Rd × Wr)} {u ret v}
    (h : OtherAccess (⟨fp,.rmw sc u ret v⟩ : Access Loc Nat .unit))
    (hm : (∃ x tx, u = .mb x tx) ∨ u = .mbInc) : False := by
  rcases hm with ⟨_,_,rfl⟩ | rfl <;> exact h.2

theorem commit_signal {c b : Nat} (h : Records c (some (.commit b)) r) :
    r.own[0]? = some [.issue .commit] ∧ UniqueSignal r 0 (mbFp c b) (.mb 1 0) := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨rfl,?_⟩
  intro n fp sc u ret v' hn _
  cases n <;> simp [Access.signal] at hn ⊢
  exact ⟨hn.1.symm,hn.2.1.symm,hn.2.2.1.symm,hn.2.2.2.1.symm⟩

theorem load_signal {c b : Nat} (h : Records c (some (.load b)) r) :
    r.own[0]? = some [.issue .bulkMb] ∧ UniqueSignal r 2 (mbFp c b) (.mb 0 (-16384)) := by
  obtain ⟨a₀,a₁,v,rest,rfl,h₀,h₁,hrest⟩ := h
  refine ⟨rfl,?_⟩
  intro n fp sc u ret v' hn hm
  rcases n with _|_|_|n <;> simp [Access.signal] at hn ⊢
  · subst a₀; exact (other h₀ hm).elim
  · subst a₁; exact (other h₁ hm).elim
  · exact ⟨hn.1.symm,hn.2.1.symm,hn.2.2.1.symm,hn.2.2.2.1.symm⟩
  · exact (other (hrest _ (List.mem_of_getElem? hn)) hm).elim

theorem UniqueSignal.named {x : Ev Loc} {u fp}
    (hs : UniqueSignal r j fp u) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) (hk : r.own[0]? = some [x])
    (ha : At f G t p 0 q) (hi : G.issueOf a = some q) (hm : G.mbUpdate a)
    {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) :
    name a = .unit t i 0 j ∧ ∃ v, G.ev a = .unit q (.signal fp u v) := by
  obtain ⟨j',fp',sc,u',ret,v,hname,hget,hev,hu⟩ := unit_index hx ha hr hp hk hi hm hn
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hs _ _ _ _ _ _ hget hu
  exact ⟨hname,v,hev⟩

theorem SendAt.same_event (ha : SendAt f G t p s a) (ha' : SendAt f G t p s a')
    (hl : Label f t p s) (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G) : a = a' := by
  obtain ⟨i,r,hr,hp,hrec⟩ := ht.record ha.reached hl
  cases s with
  | commit b m | load b m _ =>
    obtain ⟨q,hq,hi,_,hm⟩ := ha
    obtain ⟨q',hq',hi',_,hm'⟩ := ha'
    have hs := hx
    obtain ⟨name,hinj,_,hn,_⟩ := hx
    have hu : ∃ x j u, r.own[0]? = some [x] ∧ UniqueSignal r j (mbFp t.1.val b) u := by
      first
        | exact ⟨_,_,_,commit_signal (c := t.1.val) (b := b) hrec⟩
        | exact ⟨_,_,_,load_signal (c := t.1.val) (b := b) hrec⟩
    obtain ⟨_,_,_,hk,hu⟩ := hu
    exact hinj ((hu.named hs hr hp hk hq hi hm hn).1.trans (hu.named hs hr hp hk hq' hi' hm' hn).1.symm)
  | bar id n wait m seat =>
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrec
    exact At.same_event ha ha' hx hr hp rfl
  | init =>
    obtain ⟨_,_,rfl⟩ := hrec
    exact At.same_event ha ha' hx hr hp rfl
  | wait =>
    obtain ⟨_,_,rfl⟩ := hrec
    exact At.same_event ha ha' hx hr hp rfl
  | arrive | expect =>
    obtain ⟨_,rfl⟩ := hrec
    exact At.same_event ha ha' hx hr hp rfl

end Lachesis.FA4.Protocol
