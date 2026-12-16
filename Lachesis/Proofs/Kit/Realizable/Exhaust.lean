import Proofs.Kit.Realizable.Groups
import Proofs.Kit.Realizable.Ordinary
import Proofs.Kit.Realizable.Lane
import Proofs.Kit.Realizable.PollBatch

/-!
# Exhausting active instructions

With no independent step, a live thread is at a poll or a meeting.
The polls depend only on bytes. They can return at the original cut
or keep their first attempts alongside all stalled rendezvous.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded}

private theorem scan_same {M N : Mem} {es : List Effect} (h : Scan d M es)
    (same : ∀ e ∈ es, ∀ l ∈ e.fp, M l = N l) : Scan d N es := by
  induction es generalizing M N with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨⟨read,wait⟩,tail⟩ := h
    refine ⟨⟨fun v hv => Mem.Read.congr (read v hv) (same e List.mem_cons_self),wait⟩,ih tail ?_⟩
    intro x hx l hl
    have eq := same _ (List.mem_cons_of_mem _ hx) l hl
    unfold Effect.advance
    cases e.wv <;> simp only [Mem.put,eq]

namespace Polled

variable {env : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc}
    {M N : Mem} (hp : Polled env s r z)

include hp in
private theorem serial (hs : Serial d M r) (same : Retains {l | Byte l} N M) : Serial d N r := by
  apply scan_same hs
  intro x hx l hl
  simp only [steps,hp.units,List.flatMap_nil,List.nil_append] at hx
  obtain ⟨e,he,hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨b,rfl,hb⟩ := hp.own e he
  obtain rfl := Option.some.inj hx
  exact same l (.inl (hb l hl))

include hp in
private theorem stall (hs : Stalled d M r 1) (same : Retains {l | Byte l} M N) :
    Stalled d N r ((stages r).take 1).length := by
  obtain ⟨b,v,he,block,ne,read,fail⟩ := hs
  have hb : Ev.acc b ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? he,List.mem_singleton_self _⟩
  obtain ⟨b',eq,bytes⟩ := hp.own _ hb
  cases eq
  have len : ((stages r).take 1).length = 1 := by
    unfold stages
    cases h : r.own with
    | nil => simp [h] at he
    | cons => simp
  rw [len]
  exact ⟨b,v,he,block,ne,Mem.Read.congr read (fun l h => (same l (.inl (bytes l h))).symm),fail⟩

private theorem posted {a : Cut ℓ d} {offers : Th ℓ → Option Offer} {t : Th ℓ}
    (h : Polled ((ℓ.prog d).env t) (a.s t) r z) (off : offers t = none) :
    Posted a offers t r z := by
  refine ⟨h.valid,?_,?_⟩
  · intro l o y
    simp only [off,reduceCtorEq,false_and,and_false,iff_false]
    intro hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  · intro n hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction

end Polled

private theorem park_polls {text : String} (hd : decodeKernelText text = .ok d)
    (geo : Layout.Facts ℓ d) {a : Cut ℓ d}
    (no : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → False)
    {offers : Th ℓ → Option Offer} {S : Set (Th ℓ)}
    (poll : ∀ t ∈ S, PollAt ((ℓ.prog d).env t) (a.s t))
    (off : ∀ t ∈ S, offers t = none) : Parked a offers S {l | Byte l} := by
  classical
  constructor
  · rintro l ⟨_,h⟩
    cases l <;> simp_all [Loc.ByteAt,Cell,FixedWord]
  intro M ok keep
  let us := S.toFinset.toList
  have mem (t) : t ∈ us ↔ t ∈ S := by simp [us]
  have nd : us.Nodup := Finset.nodup_toList _
  rcases poll_batch hd geo ok a us nd (fun t h => poll t ((mem t).mp h)) with
    ⟨t,_,r,z,hp,hs⟩|⟨r,z,scan,ok',same,all⟩
  · obtain ⟨w,b,hb,ht,-⟩ := polled geo hp (hp.serial hs keep)
    exact (no w ⟨t,by rw [ht]; simp⟩ b hb).elim
  let st (t) := (stages (r t)).take 1
  refine ⟨Timeline.each us st,?_⟩
  rw [Timeline.events_each]
  refine ⟨scan,ok',fun l hl _ => same l hl,?_,?_⟩
  · intro t ht
    have hu := (mem t).mpr ht
    obtain ⟨hp,hs⟩ := all t hu
    rw [Timeline.column_each _ _ nd t,ite_eq_left hu]
    exact ⟨r t,z t,hp.posted (off _ ht),List.take_prefix _ _,fun _ _ hl => hp.stall hs hl⟩
  · intro t ht
    rw [Timeline.column_each _ _ nd t,ite_eq_right (mt (mem t).mp ht)]

theorem waiting {text : String} (hd : decodeKernelText text = .ok d) (geo : Layout.Facts ℓ d)
    (hc : Counts ℓ d) (a : Cut ℓ d)
    (no : ∀ (w : Wave a), w.group.Nonempty → ∀ b : Cut ℓ d, b.toPrefix = w.extended → False)
    (choices : ∀ t, ¬Exited ((ℓ.prog d).env t) (a.s t) →
      ∃ r s', Valid ((ℓ.prog d).env t) (a.s t) r s')
    (active : ∀ t g i, ((ℓ.prog d).env t).code[(a.s t).pc]? = some (g,i) →
      g.eval ((ℓ.prog d).env t) (a.s t) = some true ∧ independent i = false)
    (live : ∃ t, ¬Exited ((ℓ.prog d).env t) (a.s t)) :
    Faults ℓ d ∨ Stuck ℓ d := by
  classical
  let polls : Set (Th ℓ) := {t | PollAt ((ℓ.prog d).env t) (a.s t)}
  let crew := Finset.univ.filter fun t => ¬Exited ((ℓ.prog d).env t) (a.s t) ∧ t ∉ polls
  have mem (t) : t ∈ crew ↔ ¬Exited ((ℓ.prog d).env t) (a.s t) ∧ t ∉ polls := by simp [crew]
  have ready (t) : ∃ i x, t ∈ crew → Lane.Present a t i x ∧
      ∀ ins (M : Mem), M.Ok → Lane.Prepared d ((ℓ.prog d).env t) (a.s t) i x ins M := by
    by_cases ht : t ∈ crew
    · obtain ⟨run,np⟩ := (mem t).mp ht
      obtain ⟨r,z,hv⟩ := choices t run
      cases line : ((ℓ.prog d).env t).code[(a.s t).pc]? with
      | none => exact (run line).elim
      | some p =>
        obtain ⟨g,i⟩ := p
        obtain ⟨on_,dep⟩ := active _ _ _ line
        have mask : i.mask ≠ none := fun m => np ⟨g,i,line,on_,m,dep,r,z,hv⟩
        obtain ⟨x,legal,prep⟩ := Lane.prepare (c := t.1) (t := t.2) geo line on_ mask hv
        exact ⟨i,x,fun _ => ⟨⟨⟨g,line,on_⟩,mask,legal⟩,prep⟩⟩
    · exact ⟨.exit,0,fun h => (ht h).elim⟩
  choose i x hi using ready
  let F : Frontier a := ⟨crew,i,x,fun t h => (hi t h).1,fun t h => (hi t h).2⟩
  rcases F.meetings no geo hc with yes|⟨R,hR,words⟩
  · exact .inl (yes.resolve_left id)
  have sep : Disjoint polls (↑F.crew : Set (Th ℓ)) :=
    Set.disjoint_left.mpr fun t hp hc => ((mem t).mp hc).2 hp
  have p := park_polls hd geo no (offers := F.offers) (S := polls)
    (fun _ h => h) (fun _ h => ite_eq_right (Set.disjoint_left.mp sep h))
  have both := p.union hR sep (Set.disjoint_left.mpr fun l hb hr => words l hr hb)
  have out (t) (ht : t ∉ polls ∪ (↑F.crew : Set (Th ℓ))) : Exited ((ℓ.prog d).env t) (a.s t) := by
    by_contra live
    exact ht (.inr ((mem t).mpr ⟨live,fun h => ht (.inl h)⟩))
  right
  apply both.stuck geo _ out (fun t h => ite_eq_right (fun ht => h (.inr ht)))
  obtain ⟨t,ht⟩ := live
  exact ⟨t,by_contra fun hn => ht (out _ hn)⟩

end Lachesis.Realizable
