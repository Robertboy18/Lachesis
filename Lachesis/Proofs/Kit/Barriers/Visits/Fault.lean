import Proofs.Kit.Barriers.Visits.Meeting
import Proofs.Kit.Warp.Faults

/-!
# A meeting word identifies the same convergent visit in a warp

Use a second lane's earlier visit to contradict any strict inequality.
The guard and operand rules are checked at the original line.
-/

namespace Lachesis.Warp.Common

open Front Flow Flow.Barriers

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
  {i j k k' a a' m : Nat} {o o' : Offer} {ins ins' : Offers} {l : Loc}

variable (M : Common C tape (fun t => (runs t).length))
  (hr : (ℓ.prog d).Runs runs)

section

include M hr

private theorem noEarlier (checked : Meetings C d)
    (left : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (right : Visit (runs u) j (.meet t.1 (t.2.val/32) m))
    (lt : C.position (tape t) i < C.position (tape u) j) : False := by
  have conv := (Aligned.meetingAt (tape := tape) checked left).1
  obtain ⟨n,hn,same⟩ := Cert.previous conv lt
  obtain ⟨cta,warp⟩ := right.location hr
  have hit := Aligned.together checked M left.length (hn.trans right.length) (Fin.ext cta) warp same left
  obtain ⟨l,small,eq⟩ := right.before hr hn hit
  exact small.ne (Loc.meet.inj eq).2.2.symm

theorem position (checked : Meetings C d)
    (left : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (right : Visit (runs u) j (.meet t.1 (t.2.val/32) m)) :
    C.position (tape u) j = C.position (tape t) i := by
  apply le_antisymm (le_of_not_gt (noEarlier M hr checked left right)) (le_of_not_gt ?_)
  obtain ⟨cta,warp⟩ := right.location hr
  rw [← cta,← warp] at left right
  exact noEarlier M hr checked right left

variable {special : Flow.Line → Bool}
  (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
include ok other

theorem same (h : ownAt runs t i k a = some (.meet l o ins))
    (h' : ownAt runs u j k' a' = some (.meet l o' ins')) :
    o.site = o'.site ∧ (Checked d.body o.site = true →
      (∀ g x n, d.body[o.site]? = some (g, .dealloc x n) →
        (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg) := by
  have left := visit h
  have right := visit h'
  obtain ⟨r,atI,atK⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r',atJ,atK'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,g,z,line,facts⟩ := stepFacts ((tape t).step atI)
  obtain ⟨_,g',z',line',facts'⟩ := stepFacts ((tape u).step atJ)
  obtain ⟨mask,_,eq,site,arg⟩ := facts.meet l o ins ⟨k,a,atK⟩
  obtain ⟨_,_,_,site',arg'⟩ := facts'.meet l o' ins' ⟨k',a',atK'⟩
  rw [env_meet] at eq
  subst l
  have check : Meetings C d := meetings ok other
  have cv := (check line mask).1
  have pos := M.position hr check left right
  obtain ⟨cta,warp⟩ := right.location hr
  obtain ⟨pc,_,bits⟩ := M.matched (Fin.ext cta.symm) warp.symm left.length right.length cv pos
  rw [env_code] at line line'
  rw [←pc,line] at line'
  cases line'
  refine ⟨site.trans (pc.trans site'.symm),?_⟩
  intro cert free
  have ck : checkedI z := by simpa [Checked,site,line] using cert
  have std := regular_meeting ok other line mask
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp mask
  simp only [Cert.line,cv,ite_true,Bool.and_eq_true,hq,Option.all_some] at std
  have same := mates (ℓ := ℓ) (d := d) (t := t) (t' := u) cta.symm warp.symm
  apply argOf_eq same.window bits std.1.1.2 (arg ck) (arg' ck)
  intro x n eq
  apply free g x n
  rw [site,line,eq]

end

/-!
## A returned warp meeting cannot have faulted

The failure analysis is the one in Warp.Faults. Replace just the
site and argument premise with the corresponding visit theorem.
All other faults still need their instruction's next step.
-/

section

variable {special : Flow.Line → Bool}
  (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
  (free : FreeAgrees ℓ d runs)
include M hr ok other free

theorem unanimous (h : ownAt runs t i k a = some (.meet l o ins)) :
    ins.all (·.site == o.site) = true ∧ (Checked d.body o.site = true → ins.all (·.arg == o.arg) = true) := by
  have valid : ∀ q y, ins q = some y →
      y.site = o.site ∧ (Checked d.body o.site = true → y.arg = o.arg) := by
    intro q y atQ
    obtain ⟨u,n,v,b,input,meet,-⟩ := (hr.2.1 t i k a l o ins h q y).1 atQ
    obtain ⟨site,args⟩ := M.same hr ok other h meet
    exact ⟨site.symm,fun checked => (args checked fun g x m =>
      free t i k a u n v b l o y ins input g x m h meet).symm⟩
  have all : ∀ p : Offer → Bool, (∀ q y, ins q = some y → p y) → ins.all p := by
    intro p pass
    simp only [Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
    intro q
    cases hq : ins q with
    | none => rfl
    | some y => simpa using pass q y hq
  exact ⟨all _ fun _ _ iq => beq_iff_eq.mpr (valid _ _ iq).1,
    fun ck => all _ fun _ _ iq => beq_iff_eq.mpr ((valid _ _ iq).2 ck)⟩

variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  (unpaired : d.paired = false) (whole : ℓ.nthreads % 32 = 0) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
include unpaired whole he ha

theorem advance {s s' : TState Reg} {r : StepOut Loc}
    (atI : (runs t)[i]? = some r) (step : Valid ((ℓ.prog d).env t) s r s') : s'.fault = false := by
  apply Bool.eq_false_of_not_eq_true
  intro bad
  obtain ⟨g,z,x,input,line,mask,⟨k,j,meet⟩,-,miss⟩ := step_fault step bad
  have own : ownAt runs t i k j = some (.meet (((ℓ.prog d).env t).meet s.meets) ⟨s.pc,x⟩ input) := by
    simpa only [ownAt,atI,Option.bind_some] using meet
  obtain ⟨site,arg⟩ := M.unanimous hr ok other free own
  rw [env_code] at line
  have check := regular_meeting ok other line mask
  rcases miss with wrong | ⟨ck,wrong⟩ | ⟨tr,ds,y,rfl⟩ | ⟨tr,y,xs,rfl⟩ | ⟨⟨_,q,no⟩,v,b,sem,y,wait⟩
  · exact Bool.false_ne_true (wrong.symm.trans (show MeetOk s input = true from site))
  · exact Bool.false_ne_true (wrong.symm.trans (show ArgOk x input = true from arg (by simp [Checked,line,ck])))
  all_goals try (obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp mask
                 simp only [Cert.line,hm,Cert.argU,Option.all_some,Option.isNone_some] at check
                 split at check <;> simp at check)
  rw [peers whole,env_meet] at wait
  have actual : ownAt runs t i v b = some
      (.acc ⟨[.meet t.1 (t.2 / 32) s.meets],.read sem (.wait (.reached 32)) y⟩) := by
    simpa [ownAt,atI] using wait
  obtain ⟨e,ev⟩ := he.own_event actual
  have := instance_full unpaired whole hr he.upTo (covered he) ha own ev q
  simp [no] at this

theorem noFault {s : TState Reg}
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) : s.fault = false := by
  have go {rs : List (StepOut Loc)} {x : TState Reg} (h : Run ((ℓ.prog d).env t) x rs s)
      (sub : ∀ r ∈ rs, r ∈ runs t) (hf : x.fault = false) : s.fault = false := by
    induction rs generalizing x with
    | nil => subst h; exact hf
    | cons r rs ih =>
      obtain ⟨y,hv,h⟩ := h
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp (sub r (by simp))
      exact ih h (fun r hr => sub r (List.mem_cons_of_mem _ hr))
        (M.advance hr ok other free unpaired whole he ha hn hv)
  exact go run (fun _ h => h) rfl

end

end Lachesis.Warp.Common
