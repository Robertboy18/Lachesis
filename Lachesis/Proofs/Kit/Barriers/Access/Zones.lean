import Proofs.Kit.Barriers.Access.Isolation
import Proofs.Kit.Barriers.Dispatch.Channel

/-!
# From successful address checks to actual events

Use just the name of an event in the chosen execution. A barrier or
response at the end of a restricted execution needs no later event.
-/

namespace Lachesis.Flow.Barriers

open Front Exec.Protocol Prog

variable {Q E : Type} [DecidableEq Q] {ℓ : KLaunch} {d : KDecoded} {s : Description Q}
  {g : Schedule Q LocalWord Nat} {v : String} {finish : Q} {base : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {zones : List Band} {z : Band} {j : Fin ℓ.nctas} {b : Nat}

namespace Band

variable (block : Blocks s d ℓ v finish) (ready : s.Evidence d g)
  (passes : (audit zones).Passes tape)

include block ready passes in
private theorem step {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n r}
    (p : Marked ℓ d t.1.val t.2.val) (part : p.band ∈ zones) (hr : (runs t)[n]? = some r) :
    ∃ line, d.body[((tape t).st n).pc]? = some line ∧ p.Fits line r := by
  have hv := (tape t).step hr
  obtain ⟨_,g,i,hi,_⟩ := Warp.stepFacts hv
  refine ⟨(g,i),hi,?_⟩
  obtain ⟨u,hu⟩ := ready.supports (List.mem_of_getElem? hi)
  unfold Valid at hv
  rw [hi] at hv
  rcases post_of_step hv with ⟨hg,took⟩ | ⟨_,rfl,_⟩
  · apply Marked.inspected (block.addressed (fun _ _ => 0) t) hu _ took
    intro ne
    obtain ⟨vs,eq,allow⟩ := passes (List.getElem?_eq_some_iff.mp hr).1 hi hg ne
    exact ⟨vs,eq,List.all_eq_true.mp allow _ part⟩
  simp [Marked.Fits]

variable (bases : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads),
    (s.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base = base)
  (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))

include block ready passes bases hn in
theorem owns (part : z ∈ zones) (inside : z.first ≤ base+b ∧ base+b < z.stop)
    {y} (touch : G.In y (.byte v (some (j,none)) b)) (mem : G.IsMemOp y) (ni : ¬G.IsInit y) :
    (z.owner = .counter ∧ (G.IsMbarInit y ∨ G.mbUpdate y ∨ ∃ x ∈ G.acc? y, x.2.query)) ∨
    (z.owner = .response ∧ Mailbox.User G tape j y) := by
  have one (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
      ∃ bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
        [⟨v,.shared,base,bytes,align,init⟩] := by
    rw [← bases t]
    exact (block.entry (fun _ _ => 0) t).2.2.2.1
  cases h : G.ev y with
  | init => exact (ni ⟨_,_,h⟩).elim
  | own t q k ev =>
    obtain ⟨n,i,rfl,_,atR⟩ := own_name hn h
    obtain ⟨r,hr,slot⟩ := Option.bind_eq_some_iff.mp atR
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp slot
    obtain ⟨line,hline,fit⟩ := step block ready passes ⟨z,v,base,block.single,block.unpaired,one t,j,b,inside⟩ part hr
    cases ev with
    | acc ac =>
      have use := fit.1 st (List.mem_of_getElem? hs) ac (List.mem_of_getElem? hx)
      simp only [Exec.In,Exec.fp,h] at touch
      rcases use touch with ⟨tag,act⟩ | ⟨tag,cta,x,w,u,line⟩
      · refine .inl ⟨tag,?_⟩
        obtain ⟨fp,op⟩ := ac
        rcases act with ⟨c,eq⟩ | ⟨sem,k,tx,ret,w,eq⟩ | query
        · dsimp only at eq
          subst op
          exact .inl ⟨_,_,_,_,_,h⟩
        · dsimp only at eq
          subst op
          exact .inr (.inl (.inl ⟨k,tx,by rw [Exec.upd?,Exec.acc?,h]; rfl⟩))
        · refine .inr (.inr ?_)
          cases op with
          | read _ kind _ =>
            cases kind with
            | test cond | wait cond =>
              cases cond <;> first | contradiction | simp [Exec.acc?,h,Op.mapR,Op.query]
            | _ => contradiction
          | _ => contradiction
      exact .inr ⟨tag,.vector (Fin.ext cta) h (hline.trans (congrArg some line))⟩
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,h] at mem
  | unit i ac =>
    obtain ⟨t,n,u,k,r,a,_,hr,entry,issue,equal⟩ := unit_name hn h
    obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp entry
    obtain ⟨_,_,fit⟩ := step block ready passes ⟨z,v,base,block.single,block.unpaired,one t,j,b,inside⟩ part hr
    have use := fit.2 us (List.mem_of_getElem? hu) a (List.mem_of_getElem? hx)
    simp only [Exec.In,Exec.fp,h] at touch
    have eq := (Access.mk.inj equal).1
    rw [eq] at touch
    rcases use touch with ⟨tag,k,tx,x,sig⟩ | ⟨tag,cta,x,write,source⟩
    · refine .inl ⟨tag,.inr (.inl (.inl ⟨k,tx,?_⟩))⟩
      have op := (Access.mk.inj equal).2
      rw [sig] at op
      obtain ⟨fp,o⟩ := ac
      cases o <;> simp [Access.signal,Op.mapR] at op
      rw [Exec.upd?,Exec.acc?,h]
      simp [op]
    have pos : u = 0 := by
      have valid := hn i
      cases u
      · rfl
      simp [evAt,issue,ownAt,hr,source] at valid
    subst u
    have event := ev_own hn issue (show ownAt runs t n 0 0 = some (.issue (.tryCancel x)) by
      simp [ownAt,hr,source])
    refine .inr ⟨tag,.response (Fin.ext cta) event (by rw [Exec.issueOf,h]) ?_⟩
    have op := (Access.mk.inj equal).2
    rw [write] at op
    obtain ⟨fp,o⟩ := ac
    cases o <;> simp [Op.mapR] at op
    simp [Exec.WriteOnly,Exec.Writes,Exec.Reads,Exec.acc?,h,Op.writes,Op.reads]

end Band

end Lachesis.Flow.Barriers

/-! ## Two uses of the same bounded footprint -/

namespace Lachesis.Flow.Barriers.Band

open Front Exec.Protocol Prog

variable {Q E : Type} [DecidableEq Q] {ℓ : KLaunch} {d : KDecoded} {s : Description Q}
  {g : Schedule Q LocalWord Nat} {v : String} {finish : Q} {base : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {zones : List Band} {z : Band} {j : Fin ℓ.nctas} {b : Nat}

variable (block : Blocks s d ℓ v finish) (ready : s.Evidence d g)
  (passes : (audit zones).Passes tape)
  (bases : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads),
    (s.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base = base)
  (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))

include block ready passes bases hn

theorem reserved (part : z ∈ zones) (tag : z.owner = .counter)
    (covers : z.first ≤ base+b ∧ base+b+8 ≤ z.stop) :
    Reserved G (LocalWord.fp v j (.mb b)) := by
  intro y l touch area mem
  by_cases hi : G.IsInit y
  · exact .inl hi
  simp only [LocalWord.fp] at area
  split at area
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp area
    rw [List.mem_range] at hu
    have h := owns (j := j) block ready passes bases hn part (b := b+u) (by omega) touch mem hi
    exact .inr (h.resolve_right (fun e => by rw [tag] at e; cases e.1)).2
  contradiction

theorem separate (part : z ∈ zones) (tag : z.owner = .response)
    (covers : z.first ≤ base+b ∧ base+b+16 ≤ z.stop) :
    Mailbox.Separate G tape v b := by
  intro j l area y hi mem touch
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp area
  rw [List.mem_range] at hu
  have h := owns (j := j) block ready passes bases hn part (b := b+u) (by omega) touch mem hi
  exact (h.resolve_left (fun e => by rw [tag] at e; cases e.1)).2

end Lachesis.Flow.Barriers.Band
