import Proofs.Kit.Barriers.Program.Calls

/-!
# A common projection before agreement on work

Different lanes can have taken different branches. Keep a subset of
words. Assign each control cut a state of a simpler machine. On each
edge, either nothing selected happened and the state stays put (or
the path ends), or the state determines both the selected packets
and the successor. A terminating edge may be a proper prefix of
these packets. Recheck the phase invariant after erasing. This
lets each lane give an independent path without assuming agreement
on values obtained from the protocol itself.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

section

structure Factor (Q R : Type) where
  keep : LocalWord → Bool
  state : Q → R

namespace Factor

variable {Q R : Type} [DecidableEq Q] [DecidableEq R] (f : Factor Q R)
  (g : Schedule Q LocalWord Nat)

def erase (l : EventList) := l.filter fun x => f.keep x.word

/-- Prefer the longest candidate. A drain can consume a proper
prefix of a normal transition. All choices are checked below. -/
def step (states : List Q) (r : R) : Option (EventList × R) :=
  let items := states.flatMap fun q =>
    if f.state q = r then
      (g.out q).filterMap fun (l,y) =>
        if (f.erase l).isEmpty then none else some (f.erase l,f.state y)
    else []
  (items.mergeSort fun x y => x.1.length ≥ y.1.length).head?

def graph (states : List Q) : Schedule R LocalWord Nat :=
  ⟨g.mode,f.state g.start,fun r => (f.step g states r).toList⟩

def check (states : List Q) (fuel : Nat) : Bool :=
  let a := f.graph g states
  (g.start ∈ states) && a.accept fuel && states.all fun q =>
    (g.out q).all fun (l,y) =>
      (y ∈ states) &&
      (if (f.erase l).isEmpty then f.state q == f.state y || (g.out y).isEmpty
       else if (g.out y).isEmpty then (a.out (f.state q)).any fun z => decide (f.erase l <+: z.1)
       else a.out (f.state q) == [(f.erase l,f.state y)])

variable {g} {f : Factor Q R} {states : List Q} {fuel : Nat}

structure Projects (f : Factor Q R) (g : Schedule Q LocalWord Nat)
    (a : Schedule R LocalWord Nat) : Prop where
  mode : a.mode = g.mode
  valid : ∃ fuel, a.accept fuel
  path : ∀ {l}, g.Path g.start l → ∃ u, a.Path a.start u ∧ f.erase l <+: u
  inherits : ∀ {r e}, e ∈ a.out r → ∃ q v, v ∈ g.out q ∧ e.1 = f.erase v.1
  single : ∀ r x y, x ∈ a.out r → y ∈ a.out r → x = y

theorem sound (ok : f.check g states fuel) : f.Projects g (f.graph g states) := by
  let a := f.graph g states
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨rfl,⟨_,ok.1.2⟩,?_,?_,?_⟩
  · intro l path
    suffices ∀ {q : Q} {xs}, g.Path q xs → q ∈ states →
        ∃ u, a.Path (f.state q) u ∧ f.erase xs <+: u from
      this path ok.1.1
    intro q xs walk
    induction walk with
    | stop => exact fun _ => ⟨[],.stop _,List.nil_prefix⟩
    | @more q l r xs edge rest ih =>
      intro mem
      obtain ⟨hr,matchStep⟩ := ok.2 _ mem (l,r) edge
      have tails : (g.out r).isEmpty → xs = [] := by
        intro done
        cases rest with
        | stop => rfl
        | more h _ => rw [List.isEmpty_iff.mp done] at h; contradiction
      have concat : f.erase (l ++ xs) = f.erase l ++ f.erase xs := List.filter_append _ _
      rw [concat]
      split at matchStep
      · rename_i empty
        rw [List.isEmpty_iff.mp empty,List.nil_append]
        rcases (Bool.or_eq_true _ _).mp matchStep with eq | done
        · rw [beq_iff_eq.mp eq]
          exact ih hr
        · rw [tails done]
          exact ⟨[],.stop _,List.nil_prefix⟩
      split at matchStep
      · rename_i done
        obtain ⟨⟨ls,y⟩,edge',part⟩ := List.any_eq_true.mp matchStep
        rw [tails done,show f.erase [] = [] from rfl,List.append_nil]
        exact ⟨_,.more edge' (.stop y),by rw [List.append_nil]; exact of_decide_eq_true part⟩
      · obtain ⟨u,tail,⟨ys,rfl⟩⟩ := ih hr
        exact ⟨_,.more (l := f.erase l) (by rw [beq_iff_eq.mp matchStep]; exact List.mem_cons_self)
          tail,⟨ys,List.append_assoc ..⟩⟩
  · intro r e he
    simp only [graph,Option.mem_toList,step] at he
    have mem := List.mem_mergeSort.mp (List.mem_of_mem_head? he)
    obtain ⟨q,_,he⟩ := List.mem_flatMap.mp mem
    split at he
    · obtain ⟨⟨v,y⟩,hy,hv⟩ := List.mem_filterMap.mp he
      split at hv <;> cases hv
      exact ⟨q,_,hy,rfl⟩
    contradiction
  · intro r x y hx hy
    simp only [graph,Option.mem_toList] at hx hy
    exact Option.some.inj (hx.symm.trans hy)

variable {a : Schedule R LocalWord Nat}

omit [DecidableEq Q] in
theorem Projects.comparable (h : f.Projects g a) {r : R} {u v}
    (left : a.Path r u) (right : a.Path r v) : u <+: v ∨ v <+: u := by
  induction left generalizing v with
  | stop => exact .inl List.nil_prefix
  | @more r l r' u hx _ ih =>
    cases right with
    | stop => exact .inr List.nil_prefix
    | @more _ k t v hy tail =>
      cases h.single _ _ _ hx hy
      rcases ih tail with ⟨s,rfl⟩ | ⟨s,rfl⟩
      · exact .inl ⟨s,List.append_assoc ..⟩
      · exact .inr ⟨s,List.append_assoc ..⟩

omit [DecidableEq Q] in
theorem Projects.common (h : f.Projects g a) {T : Type} [Finite T] [Nonempty T]
    (words : T → EventList) (paths : ∀ t, a.Path a.start (words t)) :
    ∃ l, a.Path a.start l ∧ ∀ t, words t <+: l := by
  classical
  let := Fintype.ofFinite T
  obtain ⟨t,_,greatest⟩ := Finset.exists_max_image Finset.univ
    (fun t => (words t).length) Finset.univ_nonempty
  refine ⟨_,paths t,?_⟩
  intro u
  rcases h.comparable (paths t) (paths u) with lt | gt
  · rw [lt.eq_of_length_le (greatest u (Finset.mem_univ u))]
  exact gt

end Factor

end

/-!
## Keeping just some words of each lane's actual observations

Always keep the initialization list. Selecting a named acquire also selects its immediately preceding post.
In particular filtering cannot change the ticket of a retained acquire.
-/

section

variable {Q : Type} {keep : LocalWord → Bool}

def selected (keep : LocalWord → Bool) : Pulse → Bool
  | .post w _ | .wait w _ => keep w
  | .init .. => true

private theorem filter_index {α : Type} {p : α → Bool} {l : List α} {n : Nat} {x : α}
    (h : (l.filter p)[n]? = some x) :
    ∃ i, l[i]? = some x ∧ p x ∧ n = ((l.take i).filter p).length := by
  induction l generalizing n with
  | nil => simp at h
  | cons y l ih =>
    rw [List.filter_cons] at h
    split at h
    · rename_i yes
      cases n with
      | zero =>
        cases h
        exact ⟨0,rfl,yes,rfl⟩
      | succ n =>
        obtain ⟨i,hi,hp,rfl⟩ := ih h
        exact ⟨i+1,hi,hp,by simp [yes]⟩
    · rename_i no
      obtain ⟨i,hi,hp,rfl⟩ := ih h
      exact ⟨i+1,hi,hp,by simp [no]⟩

theorem Paired.filter {v} (h : Paired v) (keep : LocalWord → Bool) :
    Paired (v.filter (selected keep ∘ Prod.snd)) := by
  intro i n w hi
  obtain ⟨r,hr,hk,eq⟩ := filter_index hi
  obtain ⟨j,u,rfl,hj⟩ := h r n w hr
  change keep w = true at hk
  let p : Nat × Pulse → Bool := selected keep ∘ Prod.snd
  have part : ((v.take (j+1)).filter p) <+: v.filter p := by
    exact ⟨(v.drop (j+1)).filter p,by rw [← List.filter_append,List.take_append_drop]⟩
  obtain ⟨tl,tail⟩ := part
  have step : v.take (j+1) = v.take j ++ [(n,.post w u)] := by
    obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.take_succ_eq_append_getElem b,e]
  change i = ((v.take (j+1)).filter p).length at eq
  rw [step,List.filter_append,show [(n,Pulse.post w u)].filter p = [(n,.post w u)] by
    simp [p,selected,hk]] at tail eq
  refine ⟨((v.take j).filter p).length,u,by simpa using eq.symm,?_⟩
  change (v.filter p)[_]? = _
  rw [← tail,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem filter_projection {role : Nat} {seats : LocalWord → Nat → Upd → Nat}
    (keep : LocalWord → Bool) (code : EventList) :
    (project code role seats).filter (selected keep) = project (code.filter (fun p => keep p.word)) role seats := by
  induction code with
  | nil => rfl
  | cons p rest ih =>
    simp only [project,List.flatMap_cons,List.filter_append,List.filter_cons] at *
    rw [ih]
    cases hp : keep p.word <;> cases ha : p.action <;>
      by_cases eq : p.role = role <;> simp [*,selected]

theorem Observed.select {v} {code whole : EventList} {c : Crew Q}
    {win : Nat → Nat} {a i : Nat} (obs : Observed v (code.flatMap (c.portion win a i)))
    (part : code.filter (fun p => keep p.word) <+: whole) :
    Observed (v.filter (selected keep ∘ Prod.snd)) (whole.flatMap (c.portion win a i)) := by
  refine ⟨?_,obs.ordered.sublist (List.filter_sublist),obs.paired.filter _⟩
  obtain ⟨xs,hx⟩ := obs.agrees
  obtain ⟨ys,hy⟩ := part
  have h := congrArg (List.filter (selected keep)) hx
  rw [List.filter_append,List.filter_map, Crew.flat,filter_projection] at h
  rw [← hy,List.flatMap_append,Crew.flat,← h]
  exact ⟨_,List.append_assoc .. |>.symm⟩

end

/-!
## Follow a projected stream without a loop hypothesis

Scan to a directed guard or exit. At every guard try both answers
independently. Use the same register transfer and observe all operands.
Check every initialization, and only signals for the selected words. When a lane needs another
edge this check requires the edge to have a pulse for it.
-/

section

variable {Q R : Type} (l : Lane Q) (a : Schedule R LocalWord Nat) (keep : LocalWord → Bool)

/-- The state *after* the edge in progress and the lane's remaining pulses. -/
abbrev Cursor (R : Type) := R × List Pulse

def Lane.consume (pc : Nat) : Cursor R → List Pulse → Except Error (Cursor R)
  | c, [] => .ok c
  | (r,w), x::xs =>
    let next := if w.isEmpty then (a.out r).head?.map fun (u,v) =>
      (v,project u l.role l.seats) else some (r,w)
    match next with
    | some (t,y::ys) =>
      if x = y then Lane.consume pc (t,ys) xs else .error (.mismatch pc [y] [x])
    | _ => .error (.residual pc)

def directs (p : Program) (pc : Nat) :=
  (p.sites[(p.sites[pc]?.getD {}).next]?.getD {}).directed

abbrev Point (R : Type) := Head × Cursor R

variable (p : Program)

def Lane.fork (b : Bool) : Nat → Nat → Bank → Cursor R → Except Error (Option (Point R))
  | 0,pc,_,_ => .error (.fuel pc)
  | n+1,pc,bank,c =>
    match tick p l.inp (fun _ => some b) pc bank with
    | .error e => .error e
    | .ok m =>
      match l.consume a pc c (m.got.filter (selected keep)) with
      | .error e => .error e
      | .ok u =>
        if m.exits then .ok none
        else if directs p pc then .ok (some (checkpoint p m.next m.bank,u))
        else Lane.fork b n m.next m.bank u

def Lane.turn (z : Point R) (b : Bool) :=
  l.fork a keep p b (p.code.size+1) z.1.pc z.1.resume z.2

/-- Preload one edge so that the same insertion of initializations
is checked by the guided and the independent replays. No later
initialization may pass as a stutter. -/
def opening := (a.out a.start).head?.getD ([],a.start)

variable (q : Q)

def Lane.first : Point R :=
  (l.start,(opening a).2,l.insertInits q (project (opening a).1 l.role l.seats))

variable [DecidableEq R]

def Lane.explore (fuel : Nat) : Except Error (List (Point R)) := do
  let mut todo := [l.first a q]
  let mut states := []
  for _ in [:fuel] do
    let z::zs := todo | return states
    todo := zs
    if z ∈ states then continue
    states := z::states
    for b in [false,true] do
      if let some y ← l.turn a keep p z b then todo := y::todo
  return states

def Lane.stable (states : List (Point R)) : Bool :=
  decide (l.first a q ∈ states) && states.all fun z =>
    [false,true].all fun b =>
      match l.turn a keep p z b with
      | .error _ => false
      | .ok none => true
      | .ok (some y) => decide (y ∈ states)

def Lane.free (fuel : Nat) : Bool :=
  match l.explore a keep p q fuel with
  | .error _ => false
  | .ok states => signals (l.first a q).2.2 == project (opening a).1 l.role l.seats &&
      l.stable a keep p q states

end

/-! ## A cursor moves only along real edges -/

section

variable {Q R : Type} {l : Lane Q} {a : Schedule R LocalWord Nat} {pc : Nat}
  {c u : Cursor R} {xs : List Pulse} {ys : EventList}

theorem Lane.extend (h : l.consume a pc c xs = .ok u) (rest : a.Path u.1 ys) :
    ∃ zs, a.Path c.1 zs ∧
      c.2 ++ project zs l.role l.seats = xs ++ (u.2 ++ project ys l.role l.seats) := by
  induction xs generalizing c with
  | nil => rw [consume] at h; cases h; exact ⟨_,rest,rfl⟩
  | cons x xs ih =>
    rcases c with ⟨r,_|⟨y,w⟩⟩
    · cases he : (a.out r).head? with
      | none => simp [consume,he] at h
      | some e =>
        obtain ⟨v,t⟩ := e
        cases hx : project v l.role l.seats with
        | nil => simp [consume,he,hx] at h
        | cons y w =>
          simp only [consume,List.isEmpty_nil,ite_true,he,Option.map_some,hx] at h
          split at h
          · rename_i eq
            subst y
            obtain ⟨zs,path,covers⟩ := ih h
            refine ⟨_,.more (List.mem_of_mem_head? he) path,?_⟩
            change w ++ _ = _ at covers
            have append : project (v ++ zs) l.role l.seats =
                project v l.role l.seats ++ project zs l.role l.seats := List.flatMap_append
            rw [List.nil_append,append,hx,List.cons_append,covers,List.cons_append]
          contradiction
    · simp only [consume,List.isEmpty_cons,Bool.false_eq_true,ite_false] at h
      split at h
      · rename_i eq
        subst y
        obtain ⟨zs,path,covers⟩ := ih h
        exact ⟨zs,path,congrArg (List.cons x) covers⟩
      contradiction

end

end Lachesis.Flow.Barriers
