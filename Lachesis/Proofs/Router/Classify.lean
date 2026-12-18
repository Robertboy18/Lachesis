import Proofs.Router.Trace
import Proofs.Router.Suppliers
import Proofs.Router.Resources

/-!
# Reading events from a router trace

An ordinary load is from one of the trace's inputs. A store is the only
event in its record, and the preceding trace determines a smaller write
number for every earlier store. The only other memory operations are
on rendezvous words or on the CTA barrier word.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {u : Nat → Offers}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {rs : List (StepOut Loc)} {i j k v : Nat} {fp : List Loc} {l : Loc}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {e : E}

theorem checked_barrier (hd : decodeKernelText text = .ok d) : barrierCheck d := by
  have h : (decodeKernelText text).toOption.any barrierCheck = true := by native_decide
  rw [hd] at h
  exact h

/-- A store in the prefix uses a strictly earlier write number. -/
theorem Trace.store (h : Trace t u rs i k) (hj : j < i)
    (he : rs[j]? = some ⟨[[.acc ⟨fp,.write .weak v⟩]],[]⟩) :
    ∃ m < k, Trace t u rs j m ∧ Store t u m fp v := by
  rcases h.at_record hj he with other | ⟨m,hm,prev,fp',v',hs,eq⟩
  · cases other with
    | load hx =>
      obtain ⟨_,_,h,-⟩ := hx _ (List.mem_singleton_self _)
      cases h
  · cases eq
    exact ⟨m,hm,prev,hs⟩

theorem Trace.published (h : Trace t u rs i k) (hj : j < i)
    {r : StepOut Loc} (he : rs[j]? = some r) {s p : Nat} {c : Nat} {a : Val}
    (hm : (r.own[s]?).bind (·[p]?) =
      some (.acc ⟨[.bar c 0],.rmw (.strong (.relaxed,.release) .cta) (.bar (0, none) 0 256 1) none a⟩)) :
    Published t u rs j := by
  obtain ⟨st,hst,hx⟩ := Warp.bind_getElem_mem hm
  have hs := List.mem_of_getElem? hst
  have hy := List.mem_of_getElem? hx
  rcases h.at_record hj he with other | ⟨-,-,-,_,_,-,rfl⟩
  · cases other with
    | bar hp => exact hp
    | load hl =>
      simp only [List.mem_singleton] at hs
      subst st
      obtain ⟨_,_,h,-⟩ := hl _ hy
      cases h
    | empty => simp at hs
    | exit => simp at hs; subst st; simp at hy
    | warp => simp at hs; rcases hs with rfl | rfl <;> simp at hy
  · simp at hs
    subst st
    simp at hy

theorem InBuffer.heap {x off size} (h : InBuffer ℓ x off size fp) (hl : l ∈ fp) :
    ∃ a b, l = .heap a b := by
  obtain ⟨_,_,hb⟩ := h.atByte l hl
  obtain ⟨_,_,_,_,he⟩ := KLaunch.allocLoc_heap hb
  exact ⟨_,_,he⟩

theorem sharedWord_byte {c p} (hl : l ∈ sharedWord c p) :
    ∃ name b, l = .byte name (some (c,none)) b := by
  unfold sharedWord at hl
  split_ifs at hl <;> obtain ⟨_,_,rfl⟩ := List.mem_map.1 hl <;> exact ⟨_,_,rfl⟩

theorem localWord_byte {p} (hl : l ∈ localWord t p) :
    ∃ b, l = .byte depot.name (some (t.1,some t.2)) b := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.1 hl
  exact ⟨_,rfl⟩

theorem Input.nonempty (h : Input t rs i fp) : fp ≠ [] := by
  cases h with
  | param hn _ => exact hn
  | host _ hs hb => exact List.ne_nil_of_length_pos (by rw [hb.length]; exact hs)
  | shared => unfold sharedWord; split_ifs <;> simp
  | «local» => simp [localWord]

theorem Store.nonempty (h : Store t u k fp v) : fp ≠ [] := by
  cases h with
  | output ho hp =>
    apply List.ne_nil_of_length_pos
    rw [hp.length]
    cases ho <;> decide
  | shared => unfold sharedWord; split_ifs <;> simp
  | «local» => simp [localWord]

/-- The ordinary accesses in the trace. Vector loads have a separate event for
each scalar. Every store here occupies a record of its own. -/
def Payload (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (e : E) : Prop :=
  (∃ t i fp v, G.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩) ∧ Input t (runs t) i fp) ∨
    ∃ t i fp v, G.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak v⟩) ∧
      (runs t)[i]? = some ⟨[[.acc ⟨fp,.write .weak v⟩]],[]⟩

theorem classify (hc : barrierCheck d) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hi : ¬G.IsInit e) :
    ¬G.IsNc e ∧ ¬G.mbUpdate e ∧
    (G.IsMemOp e → Payload runs G e ∨ (∃ c w m, G.fp e = [.meet c w m]) ∨
      ∃ c : Fin ℓ.nctas, G.fp e = [.bar c 0]) := by
  obtain ⟨_,_,_,hn,-⟩ := he
  rcases Prog.name_cases hn (no_units hc hr) e with ⟨_,_,ha⟩ | ⟨t,i,k,j,x,_,hown,hx⟩
  · exact absurd ⟨_,_,ha⟩ hi
  obtain ⟨r,hi,hmem⟩ := Option.bind_eq_some_iff.1 hown
  obtain ⟨st,hst,hj⟩ := Warp.bind_getElem_mem hmem
  obtain ⟨_,ht⟩ := ht t
  rcases ht.at_record (List.getElem?_eq_some_iff.1 hi).choose hi with other | ⟨-,-,-,fp,v,-,rfl⟩
  swap
  · cases k <;> simp at hst
    subst st
    cases j <;> simp at hj
    subst x
    refine ⟨?_,?_,fun _ => .inl (.inr ⟨_,_,_,_,hx,hi⟩)⟩ <;>
      simp [Exec.IsNc,Exec.mbUpdate,Exec.upd?,Exec.acc?,hx]
  cases other
  case load xs h =>
    cases k <;> simp at hst
    subst st
    obtain ⟨fp,v,rfl,hin⟩ := h _ (List.mem_of_getElem? hj)
    refine ⟨?_,?_,fun _ => .inl (.inl ⟨_,_,_,_,hx,hin⟩)⟩ <;>
      simp [Exec.IsNc,Exec.mbUpdate,Exec.upd?,Exec.acc?,hx]
  all_goals
    rcases k with _ | _ | _ | _ | k <;> simp at hst <;> subst st <;>
      rcases j with _ | _ | j <;> simp at hj <;> subst x
  all_goals
    simp [Exec.IsNc,Exec.mbUpdate,Exec.upd?,Exec.acc?,Exec.IsMemOp,Exec.Reads,Exec.Writes,hx]
  all_goals
    intros
    first
      | exact .inr (.inl ⟨t.1,t.2.val/32,_,by rw [Exec.fp,hx]; rfl⟩)
      | exact .inr (.inr ⟨t.1,by rw [Exec.fp,hx]; rfl⟩)

/-- At an ordinary byte the classification excludes the two resource cases. -/
theorem payload_at (hc : barrierCheck d) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    {p} (hb : l.ByteAt p) (hi : ¬G.IsInit e) (hm : G.IsMemOp e) (hl : G.In e l) :
    Payload runs G e := by
  rcases (classify hc hr he ht hi).2.2 hm with h | ⟨_,_,_,h⟩ | ⟨_,h⟩
  · exact h
  all_goals
    simp [Exec.In,h] at hl
    subst l
    exact hb.elim

#print axioms checked_barrier
#print axioms classify

end Lachesis.Router
