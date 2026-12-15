import Proofs.Kit.Barriers.Program.Track

/-! # Attach actual record numbers to the checked projection -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs} {inp : Inputs}
  {i j : Nat} {xs : List Pulse}

/-- The acquire of a sync is last in the record. -/
private def Record (ps : List Pulse) : Prop :=
  match ps with
  | [] | [.post ..] | [.wait _ (some _)] => True
  | [.post w _,.wait v none] => w = v
  | _ => False

private theorem reported {z : Instr Nat} {u : Uses} {f ns} (hu : uses z = some u)
    (hr : u.report = some f) (ho : f inp ns = some xs) : Record (signals xs) := by
  have arrive {args : List (Src Nat)} (eq : u = arrival args) : Record (signals xs) := by
    subst u
    simp only [arrival,onAddress,Option.some.injEq] at hr
    subst f
    cases ns with
    | nil => contradiction
    | cons a ns =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ho
      obtain ⟨_,_,ho⟩ := ho
      split at ho <;> first | contradiction | cases ho; simp [Record,signals]
  unfold uses at hu
  split at hu
  all_goals try cases hu; contradiction
  all_goals try exact arrive (Option.some.inj hu).symm
  · cases hu
    cases hr
    cases ns with
    | nil => contradiction
    | cons a ns =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ho
      cases h
      simp [Record,signals]
  obtain ⟨p,_,he⟩ := Option.bind_eq_some_iff.mp hu
  cases hp : p.tag <;> rw [hp] at he <;> try cases he; contradiction
  all_goals try exact arrive (Option.some.inj he).symm
  case loadBox =>
    obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    cases hr
    cases ns with
    | nil => contradiction
    | cons a ns =>
      obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp ho
      rcases ns with _ | ⟨src,_ | rest⟩ <;> try contradiction
      obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp he
      cases he
      simp [Record,signals]
  case bar w =>
    cases he
    cases hr
    rcases ns with _ | ⟨id,_ | ⟨n,_ | ns⟩⟩ <;> try contradiction
    cases ho
    cases w <;> simp [Record,signals]
  all_goals
    cases he
    cases hr
    cases ns with
    | nil => contradiction
    | cons a ns =>
      obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp ho
      clear ho
      try cases ht; simp [Record,signals]
      all_goals rcases ns with _ | ⟨v,_ | rest⟩ <;> try contradiction
      all_goals
        first
        | cases ht; simp [Record,signals]
        | obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp ht; cases he; simp [Record,signals]

private theorem record {s : State} (h : observe e inp s = some xs) : Record (signals xs) := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨g,z⟩,_,v,_,h⟩ := h
  cases v with
  | false => cases h; simp [Record,signals]
  | true =>
    obtain ⟨u,hu,ho⟩ := Option.bind_eq_some_iff.mp h
    have ho := Option.eq_some_of_filter_eq_some ho
    unfold Uses.observe at ho
    cases hr : u.report with
    | none => rw [hr] at ho; cases ho; simp [Record,signals]
    | some f =>
      rw [hr] at ho
      obtain ⟨ns,_,he⟩ := Option.bind_eq_some_iff.mp ho
      exact reported hu hr he

def contacts (x : Tape e rs) (inp : Inputs) (i j : Nat) :=
  (List.range' i (j-i)).flatMap fun n =>
    (signals ((observe e inp (x.st n)).getD [])).map (n,·)

theorem contact_source {n p}
    (mem : (n,p) ∈ contacts x inp i j) :
    ∃ g z, e.code[(x.st n).pc]? = some (g,z) ∧ g.eval e (x.st n) = some true ∧ inp.source (g,z) p := by
  obtain ⟨m,_,ps⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp ps
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have hit := (List.mem_filter.mp ha).1
  cases ht : observe e inp (x.st m) with
  | none => simp [ht] at hit
  | some xs =>
    rw [ht,Option.getD_some] at hit
    simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
    obtain ⟨⟨g,z⟩,line,v,hg,h⟩ := ht
    cases v with
    | false => cases h; contradiction
    | true =>
      obtain ⟨u,_,hs⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_,_,line,hg,List.all_eq_true.mp (Option.filter_eq_some_iff.mp hs).2 _ hit⟩

def Ordered (v : List (Nat × Pulse)) :=
  v.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ ∃ w u, a.2 = .post w u ∧ b.2 = .wait w none

def Paired (v : List (Nat × Pulse)) :=
  ∀ i n w, v[i]? = some (n,.wait w none) → ∃ j u, j+1 = i ∧ v[j]? = some (n,.post w u)

private theorem Paired.append {v t} (h : Paired v) (g : Paired t) : Paired (v ++ t) := by
  intro i n w he
  by_cases hi : i < v.length
  · rw [List.getElem?_append_left hi] at he
    obtain ⟨j,u,rfl,hj⟩ := h i n w he
    exact ⟨j,u,rfl,by rwa [List.getElem?_append_left (by omega : j < v.length)]⟩
  rw [List.getElem?_append_right (by omega : v.length ≤ i)] at he
  obtain ⟨j,u,eq,hj⟩ := g _ n w he
  refine ⟨v.length+j,u,by omega,?_⟩
  rwa [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

private theorem in_record {ps : List Pulse} (n : Nat) (h : Record ps) :
    Ordered (ps.map (n,·)) ∧ Paired (ps.map (n,·)) := by
  unfold Record at h
  split at h <;> try contradiction
  all_goals
    subst_vars
    refine ⟨by simp [Ordered],?_⟩
    intro j m w he
    rcases j with _ | ⟨_ | j⟩ <;> simp at he
    all_goals obtain ⟨rfl,rfl⟩ := he; exact ⟨0,_,rfl,rfl⟩

theorem Segment.contacts_ok (h : Segment x inp i j xs) :
    (contacts x inp i j).map Prod.snd = signals xs ∧ Ordered (contacts x inp i j) ∧
    Paired (contacts x inp i j) := by
  induction h with
  | nil => simp [contacts,signals,Ordered,Paired]
  | @cons i j a b hi ho ht ih =>
    have step : contacts x inp i j =
        (signals a).map (i,·) ++ contacts x inp (i+1) j := by
      have le := ht.le
      unfold contacts
      rw [show j-i = j-(i+1)+1 by omega,List.range'_succ,List.flatMap_cons,ho]
      rfl
    rw [step]
    obtain ⟨ord,paired⟩ := in_record i (record ho)
    refine ⟨by simp [ih.1,signals],List.pairwise_append.mpr ⟨ord,ih.2.1,?_⟩,
      paired.append ih.2.2⟩
    intro y hy z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨n,hn,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,_,rfl⟩ := List.mem_range'.mp hn
    exact .inl (Nat.le_add_right (i+1) _)

end Lachesis.Flow.Barriers

/-! ## From the checked operand path to local record positions -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

structure Observed (v : List (Nat × Pulse)) (xs : List Pulse) : Prop where
  agrees : v.map Prod.snd <+: xs
  ordered : Ordered v
  paired : Paired v

namespace Observed

variable {v : List (Nat × Pulse)} {xs : List Pulse} {i j n m : Nat}
  {p q : Pulse} {w w' : LocalWord} {t : Option Bool} {u u' : Upd} (h : Observed v xs)

include h

theorem get (hi : v[i]? = some (n,p)) : xs[i]? = some p := by
  obtain ⟨s,rfl⟩ := h.agrees
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,hi]
  rfl

theorem compare (hi : v[i]? = some (n,p)) (hj : v[j]? = some (m,q)) (lt : i < j) :
    n < m ∨ n = m ∧ ∃ w u, p = .post w u ∧ q = .wait w none := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj,hf⟩ := List.getElem?_eq_some_iff.mp hj
  have g := List.pairwise_iff_getElem.mp h.ordered _ _ hi hj lt
  rw [he,hf] at g
  exact g

theorem prior (hj : v[j]? = some (m,q)) (lt : i < j) (hi : xs[i]? = some (.wait w t)) :
    ∃ n, v[i]? = some (n,.wait w t) ∧ n < m := by
  have b := lt.trans (List.getElem?_eq_some_iff.mp hj).1
  have hp := List.getElem?_eq_getElem b
  generalize v[i] = a at hp
  obtain ⟨n,p⟩ := a
  obtain rfl := Option.some.inj ((h.get hp).symm.trans hi)
  refine ⟨n,hp,(h.compare hp hj lt).resolve_right ?_⟩
  rintro ⟨_,_,_,he,_⟩
  contradiction

theorem position (hi : v[i]? = some (n,.post w u)) (hj : v[j]? = some (n,.post w' u')) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · simpa using (h.compare hi hj lt)
  · exact eq
  · simpa using (h.compare hj hi gt)

end Observed

variable {Q L : Type} [DecidableEq Q] {e : Env Nat L}
  {rs : List (StepOut L)} {x : Tape e rs} {stop : Nat}
  {s : Description Q} {g : Schedule Q LocalWord Nat} {d : KDecoded}
  {cs : List Q} {a i : Nat}

/-- A transcript from either a symbolic log or a guided replay gives
the same conclusions about exact record positions. -/
theorem Description.Evidence.observed (h : s.Evidence d g)
    (win : Nat → Nat) (ha : a < s.crew.roles) (hi : i < s.crew.size a)
    (path : (g.start::cs).IsChain fun a b => b ∈ s.sketch.next a) :
    let l := s.crew.lane a i (i == win a)
    Transcript x l.inp 0 stop (l.operands g g.start cs) →
    Observed (contacts x l.inp 0 stop) ((g.expand g.start cs).flatMap (s.crew.portion win a i)) ∧
    (∃ ys, Segment x l.inp 0 stop ys ∧ ys <+: l.operands g g.start cs) ∧
    (Exited e (x.st stop) → (contacts x l.inp 0 stop).map Prod.snd =
      (g.expand g.start cs).flatMap (s.crew.portion win a i)) := by
  intro l replay
  obtain ⟨_,_,_,_,all⟩ := h.lanes
  have route := h.visits (h.start.symm ▸ Sketch.Reaches.start) path
  have erase := Lane.erased (all l (s.crew.member ha hi _)) route
  obtain ⟨ys,seg,raw,full⟩ := replay (Nat.zero_le _)
  obtain ⟨eq,order,paired⟩ := seg.contacts_ok
  refine ⟨⟨?_,order,paired⟩,⟨ys,seg,raw⟩,?_⟩
  · rw [eq,Crew.flat,← erase]
    obtain ⟨tail,eq⟩ := raw
    exact ⟨signals tail,by rw [← eq]; simp [signals]⟩
  intro exit
  rw [eq,Crew.flat,full exit,erase]

end Lachesis.Flow.Barriers
