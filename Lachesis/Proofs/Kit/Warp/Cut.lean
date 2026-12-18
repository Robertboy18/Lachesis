import Proofs.Kit.FaultReach
import Proofs.Kit.Warp.Later
import Proofs.Kit.Flow.Tape

/-!
# Ordinary runs up to a supplier's last meeting

If cutting all threads at their first failure loses suppliers, in each
affected warp choose one with the fewest meetings before failing. Stop
the other lanes just before the next meeting of that warp. Every retained
meeting still has all its contributors, since an omitted contribution
from past a failure would itself be a supplier with a smaller count.
Reads still see the full execution.
-/

namespace Lachesis.Prog

/-- If a record with a single non-access event supplies another, its event
is a meeting and the recipient contains a meeting at the same word. -/
theorem Supplies.single {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]
    {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
    {name : E → Name Th L} {a b : Th × Nat} {x : Ev L} (hs : Supplies rs G name a b)
    (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) (ha : G.Admitted)
    (hr : (rs a.1)[a.2]? = some ⟨[[x]],[]⟩) (hx : ∀ p, x ≠ .acc p) :
    ∃ l o ins, x = .meet l o ins ∧ ∃ k j y v, ownAt rs b.1 b.2 k j = some (.meet l y v) := by
  have only {k j z} (h : ownAt rs a.1 a.2 k j = some z) : x = z := by
    cases k <;> cases j <;> simp [ownAt,hr] at h
    exact h
  rcases hs.2 with ⟨w,l,r,rf,hw,_⟩ | ⟨l,k,j,k',j',o,y,ins,v,h,h'⟩
  · have hW := (ha.wf.rf_wf _ _ _ rf).1
    cases he : G.ev w with
    | init =>
      have := hn w
      cases eq : name w <;> rw [eq] at hw this <;>
        simp [Name.record,evAt,he,Event.mapE,Option.map_eq_some_iff,Option.bind_eq_some_iff] at hw this
    | own t rec k e =>
      obtain ⟨i,j,_,eq,h⟩ := own_name hn he
      rw [eq] at hw
      cases Option.some.inj hw
      cases e <;> simp [Exec.Writes,Exec.acc?,he] at hW
      exact (hx _ (only h)).elim
    | unit =>
      obtain ⟨t,i,u,j,r',_,eq,h,h',_⟩ := unit_name hn he
      rw [eq] at hw
      cases Option.some.inj hw
      cases Option.some.inj (h.symm.trans hr)
      simp at h'
  · exact ⟨_,_,_,only h,_,_,_,_,h'⟩

end Lachesis.Prog

namespace Lachesis.Warp

open Front Prog Flow

private theorem split_meetings {L : Type} [DecidableEq L] {env : Env Reg L}
    {s z : TState Reg} {rs : List (StepOut L)} (hr : Run env s rs z) (m : Nat)
    (start : s.meets + s.fault.toNat ≤ m) :
    ∃ xs ys u, rs = xs ++ ys ∧ Run env s xs u ∧ u.meets + u.fault.toNat ≤ m ∧
      (xs = rs → u = z) ∧
      (xs ≠ rs → m < z.meets + z.fault.toNat ∧ u.meets = m ∧ Run env u ys z ∧
        ∃ r v, ys[0]? = some r ∧ Valid env u r v ∧ ∃ o ins, MeetR r (env.meet u.meets) o ins) := by
  classical
  induction rs generalizing s with
  | nil =>
    exact ⟨[],[],s,rfl,rfl,start,fun _ => (show z = s from hr).symm,fun ne => (ne rfl).elim⟩
  | cons r rs ih =>
    obtain ⟨v,hv,tail⟩ := hr
    by_cases keep : v.meets + v.fault.toNat ≤ m
    · obtain ⟨xs,ys,u,eq,run,le,whole,lost⟩ := ih tail keep
      exact ⟨r::xs,ys,u,by simp only [eq,List.cons_append],⟨v,hv,run⟩,le,
        fun h => whole (List.cons.inj h).2,fun ne => lost (fun e => ne (congrArg (r :: ·) e))⟩
    have limit := (lt_of_not_ge keep).trans_le (later_meets (Run.later tail)).1
    have last : s.meets = m ∧ ∃ o ins, MeetR r (env.meet s.meets) o ins := by
      cases hf : v.fault with
      | false =>
        obtain ⟨_,g,i,_,facts⟩ := stepFacts hv
        rw [hf,Bool.toNat_false,facts.meets hf] at keep
        split at keep
        · rename_i on
          exact ⟨by omega,facts.fires on.1 on.2⟩
        omega
      | true =>
        obtain ⟨_,_,_,_,_,_,meet,_⟩ := step_fault hv hf
        rw [hf,Bool.toNat_true,fault_meets hv hf] at keep
        exact ⟨by omega,_,_,meet⟩
    exact ⟨[],r::rs,s,rfl,rfl,start,by simp,
      fun _ => ⟨limit,last.1,⟨v,hv,tail⟩,r,v,rfl,hv,last.2⟩⟩

variable {ℓ : KLaunch} {d : KDecoded}
  {pre issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- A lane at the cut has either stopped or reached the meeting where a
peer has stopped. A failed meeting itself counts as an earlier visit. -/
def Interrupted {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) : Prop :=
  NoStep ((ℓ.prog d).env t) ((tape t).st (runs t).length) ∨
  ∃ r z o ins, Valid ((ℓ.prog d).env t) ((tape t).st (runs t).length) r z ∧
    MeetR r (((ℓ.prog d).env t).meet ((tape t).st (runs t).length).meets) o ins ∧
    ∃ u : Fin ℓ.nctas × Fin ℓ.nthreads, t.1 = u.1 ∧ t.2.val/32 = u.2.val/32 ∧
      NoStep ((ℓ.prog d).env u) ((tape u).st (runs u).length) ∧
      ((tape t).st (runs t).length).meets =
        ((tape u).st (runs u).length).meets + ((tape u).st (runs u).length).fault.toNat

/-- Cut each warp at its earliest supplier's meeting count, retaining the
actual states of its ordinary runs. A shortened lane is poised at a meeting
of that count and has a failed supplier in the same warp. -/
theorem _root_.Lachesis.Prog.Stuck.cut_warps (hst : (ℓ.prog d).Stuck pre)
    {terminal : Fin ℓ.nctas × Fin ℓ.nthreads → State}
    {tail : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    (run : ∀ t, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (pre t) (terminal t))
    (eq : ∀ t, issued t = pre t ++ tail t)
    (blocked : ∀ t, tail t ≠ [] → NoStep ((ℓ.prog d).env t) (terminal t))
    (post : ∀ t, Later ((ℓ.prog d).env t) (terminal t) (tail t))
    (hm : (ℓ.prog d).Met issued) (hs : (ℓ.prog d).Scheduled issued)
    (hx : (ℓ.prog d).Executes issued G) (ha : G.Admitted) :
    (ℓ.prog d).OrdinaryFailure ∨ ∃ name,
      (∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name)) ∧
      ∃ a b, Supplies issued G name a b ∧ (pre a.1).length ≤ a.2 ∧ b.2 < (pre b.1).length ∧
        ∃ runs, (ℓ.prog d).Runs runs ∧ (∀ t, runs t <+: pre t) ∧ runs a.1 = pre a.1 ∧
          (∀ t i k j l x ins u i' k' j' y ins', ownAt runs t i k j = some (.meet l x ins) →
            ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length) ∧
          ∃ tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t),
          (∀ t, runs t = pre t → (tape t).st (runs t).length = terminal t) ∧
          (∀ t, runs t ≠ pre t → ((tape t).st (runs t).length).fault = false) ∧
          (∀ t, ∃ ys, issued t = runs t ++ ys ∧ Later ((ℓ.prog d).env t) ((tape t).st (runs t).length) ys) ∧
          (∀ t, runs t ≠ issued t → Interrupted tape t) := by
  classical
  rcases hst.cut (fun t => ⟨_,_,run t,eq t⟩) hm hs hx ha with ordinary | ⟨name,_,hn,a,b,sup,le,lt⟩
  · exact .inl ordinary
  let key := fun t : Fin ℓ.nctas × Fin ℓ.nthreads => (t.1.val,t.2.val/32)
  let count := fun t => (terminal t).meets + (terminal t).fault.toNat
  let cross := fun k n => ∃ a b, Supplies issued G name a b ∧ (pre a.1).length ≤ a.2 ∧
    b.2 < (pre b.1).length ∧ k = key a.1 ∧ count a.1 = n
  -- In an unaffected warp the bound exceeds every lane's count.
  have bound (k) : ∃ n, cross k n ∨ n = Finset.univ.sup count + 1 := ⟨_,.inr rfl⟩
  let limit := fun k => Nat.find (bound k)
  have least {a b} (feed : Supplies issued G name a b) (le : (pre a.1).length ≤ a.2)
      (lt : b.2 < (pre b.1).length) : limit (key a.1) ≤ count a.1 :=
    Nat.find_min' (bound _) (.inl ⟨a,b,feed,le,lt,rfl,rfl⟩)
  have attained (t) (le : limit (key t) ≤ count t) : cross (key t) (limit (key t)) :=
    (Nat.find_spec (bound _)).resolve_right
      (le.trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := count) (Finset.mem_univ t)))).ne
  obtain ⟨a,b,sup,le,lt,same,level⟩ := attained a.1 (least sup le lt)
  choose runs rest state split kept low endEq lost using fun t =>
    split_meetings (run t) (limit (key t)) (Nat.zero_le _)
  have whole (t) (ok : count t ≤ limit (key t)) : runs t = pre t := by
    by_contra ne
    exact ok.not_gt (lost t ne).1
  have small (t) : runs t <+: pre t := ⟨rest t,(split t).symm⟩
  have prior (t) : pre t <+: issued t := ⟨tail t,(eq t).symm⟩
  have sub (t) : runs t <+: issued t := (small t).trans (prior t)
  have closed : ∀ {t i k j l x ins u i' k' j' y ins'}, ownAt runs t i k j = some (.meet l x ins) →
      ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length := by
    intro t i k j l x ins u i' k' j' y ins' h h'
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,_,hn,hl⟩ := (later_meets (kept t).later).2 l x ins
      (meetIn_of_mem (List.mem_of_getElem? hr) ⟨k,j,hk⟩)
    have below := hn.trans_le (low t)
    refine Nat.lt_of_not_le fun missing => ?_
    suffices ∃ q, limit (key u) ≤ q ∧ l = ((ℓ.prog d).env u).meet q by
      obtain ⟨q,hq,hu⟩ := this
      obtain ⟨cta,warp,ord⟩ := Loc.meet.inj (hl.symm.trans hu)
      have peers : key t = key u := Prod.ext cta warp
      rw [peers,ord] at below
      exact hq.not_gt below
    obtain ⟨r',hr',hk'⟩ := Option.bind_eq_some_iff.mp h'
    by_cases before : i' < (pre u).length
    · have ne : runs u ≠ pre u := fun e => missing.not_gt (by rwa [e])
      obtain ⟨_,atLimit,post,_⟩ := lost u ne
      rw [eq u,List.getElem?_append_left before,split u,List.getElem?_append_right missing] at hr'
      obtain ⟨q,hq,_,word⟩ := (later_meets post.later).2 l y ins'
        (meetIn_of_mem (List.mem_of_getElem? hr') ⟨k',j',hk'⟩)
      exact ⟨q,atLimit.ge.trans ((Nat.le_add_right _ _).trans hq),word⟩
    have hi := (List.getElem?_eq_some_iff.mp hr).choose.trans_le (small t).length_le
    have feed : Supplies issued G name (u,i') (t,i) :=
      ⟨by rintro htu; cases htu; exact before hi,
        .inr ⟨l,k',j',k,j,y,x,ins',ins,h',(ownAt_prefix sub).1 h⟩⟩
    have min := least feed (le_of_not_gt before) hi
    rw [eq u,List.getElem?_append_right (le_of_not_gt before)] at hr'
    obtain ⟨q,hq,hq'⟩ := (issued_meets (run u) (post u)).2 l y ins'
      (meetIn_of_mem (List.mem_of_getElem? hr') ⟨k',j',hk'⟩)
    exact ⟨q,min.trans hq,hq'⟩
  choose tape atCut using fun t => of_run (kept t)
  refine .inr ⟨name,hn,a,b,sup,le,lt,runs,⟨fun t => ⟨_,kept t⟩,?_,?_⟩,small,
    whole _ (by rw [level,same]),@closed,tape,
    fun t h => (atCut t).trans (endEq t h),?_,?_,?_⟩
  · intro t i k j l x ins h q o
    rw [hm _ _ _ _ _ _ _ ((ownAt_prefix sub).1 h)]
    constructor
    · rintro ⟨u,i',k',j',y,hy,hu⟩
      exact ⟨u,i',k',j',y,(ownAt_prefix sub).2 (closed h hy) hy,hu⟩
    · rintro ⟨u,i',k',j',y,hy,hu⟩
      exact ⟨u,i',k',j',y,(ownAt_prefix sub).1 hy,hu⟩
  · have take : (fun t => (issued t).take (runs t).length) = runs :=
      funext fun t => (List.prefix_iff_eq_take.mp (sub t)).symm
    exact take ▸ scheduled_take hs _
  · intro t ne
    rw [atCut t]
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := lost t ne
    exact hv.fault
  · intro t
    rw [atCut t]
    by_cases full : runs t = pre t
    · exact ⟨tail t, by rw [full,eq t], by rw [endEq t full]; exact post t⟩
    exact ⟨_,by rw [eq t,split t,List.append_assoc],later_prepend (lost t full).2.2.1 (post t)⟩
  intro t diff
  unfold Interrupted
  rw [atCut t]
  by_cases ne : runs t = pre t
  · left
    rw [endEq t ne]
    exact blocked t (fun empty => diff (by rw [ne,eq t,empty,List.append_nil]))
  obtain ⟨less,atLimit,_,r,z,_,hv,o,ins,meet⟩ := lost t ne
  obtain ⟨a,b,sup,le,lt,same,level⟩ := attained t less.le
  have full := whole a.1 (by rw [level,same])
  have inb := Needs.in_bounds hn (.inr sup) (lt.trans_le (prior _).length_le)
  have nz : tail a.1 ≠ [] := by
    intro empty
    rw [eq,empty,List.append_nil] at inb
    exact le.not_gt inb
  refine .inr ⟨r,z,o,ins,hv,meet,a.1,Fin.ext (congrArg Prod.fst same),congrArg Prod.snd same,?_,?_⟩
  · rw [atCut _,endEq _ full]
    exact blocked _ nz
  rw [atCut _,endEq _ full]
  exact atLimit.trans level.symm

#print axioms Lachesis.Prog.Stuck.cut_warps

end Lachesis.Warp
