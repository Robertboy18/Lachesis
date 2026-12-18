import Proofs.Kit.Barriers.Trace.Report

/-!
# Instruction records for phase words

The classifier inspects the actual record. No knowledge of a phase,
actor, or loop is required. A unit's signal may occur in the middle
of its access list, including when a clipped copy has a fill suffix.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L R : Type} {place : LocalWord → List L} {w : LocalWord} {r : StepOut L}

/-- A different effect, including an update of a different kind of
object such as a warp's rendezvous word. -/
def other {p : Perf} (a : Access L R p) : Prop :=
  match a.op with
  | .rmw _ u _ _ => ¬contribution u
  | _ => True

def separate : Ev L → Prop
  | .acc ⟨_,.fresh _⟩ | .acc ⟨_,.read _ (.test (.parity _)) _⟩ => False
  | .acc ⟨_,.read _ (.wait b) _⟩ => ¬phaseTest b
  | .acc a => other a
  | _ => True

private def unused : ReadAt L := ⟨0,[],.cta,.parity false,.leftover⟩

theorem Emits.silent
    (own : ∀ s ∈ r.own, ∀ e ∈ s, separate e)
    (unit : ∀ s ∈ r.unit, ∀ a ∈ s, other a) :
    ∃ z v, Emits r place [] z v := by
  refine ⟨⟨.thread,0,0⟩,unused,by simp,?_,?_,by simp,by simp,?_,?_,?_⟩
  · intro k j fp c he
    obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
    exact (show False from own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he)).elim
  · intro k j fp s b y he
    obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
    exact (show False from own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he)).elim
  · intro k j fp s u b y he hc
    obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
    exact (own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he) hc).elim
  · intro k j fp s u b y he hc
    obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
    exact (unit _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he) hc).elim
  · intro k j fp s b y he hc
    obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
    exact (own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he) hc).elim

theorem Emits.init (b : Nat) (c : MbCount) :
    ∃ z v, Emits ⟨[[.acc ⟨place (.mb b),.fresh c⟩]],[]⟩ place [.init b c.val] z v := by
  refine ⟨⟨.thread,0,0⟩,unused,?_,?_,?_,by simp,by simp,?_,by simp,?_⟩
  · rintro _ _ h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨c,rfl,rfl⟩
  · rintro (_|k) (_|j) _ _ h <;> simp at h
    cases h.2
    exact ⟨b,List.mem_singleton_self _⟩
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h
  · rintro (_|k) (_|j) _ _ _ _ _ h <;> simp at h
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h

theorem Emits.arrival (sc : Scope) (u : Upd) (v : Val) :
    ∃ z read, Emits ⟨[[.acc ⟨place w,.rmw (.strong (.relaxed,.release) sc) u (some .ret) v⟩]],[]⟩
      place [.post w u] z read := by
  refine ⟨⟨.thread,0,0⟩,unused,by simp,?_,?_,?_,by simp,?_,by simp,?_⟩
  · rintro (_|k) (_|j) _ _ h <;> simp at h
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h
  · intro x b h
    obtain ⟨rfl,rfl⟩ : x = w ∧ b = u := by simpa using h
    exact .own (sc := sc) (ret := some .ret) (v := v) rfl trivial
  · rintro (_|k) (_|j) _ _ _ _ _ h <;> simp at h
    obtain ⟨_,_,rfl,_,_⟩ := h
    exact fun _ => ⟨rfl,w,List.mem_singleton_self _⟩
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h

theorem Emits.parity (sc : Scope) (bit : Bool) (v a : Val) :
    ∃ z read, Emits ⟨[[.acc ⟨place w,.read (.strong .relaxed sc) (.test (.parity bit)) v⟩],
      [.acc ⟨place w,.read (.strong .acquire sc) (.wait (.parity bit)) a⟩]],[]⟩
      place [.wait w (some bit)] z read := by
  refine ⟨⟨.thread,0,0⟩,⟨1,place w,sc,.parity bit,a⟩,by simp,?_,?_,by simp,?_,?_,by simp,?_⟩
  · rintro (_|⟨_|k⟩) (_|j) _ _ h <;> simp at h
  · rintro (_|⟨_|k⟩) (_|j) _ _ _ _ h <;> simp at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨w,List.mem_singleton_self _,rfl,rfl⟩
  · intro x t h
    obtain ⟨rfl,rfl⟩ : x = w ∧ t = some bit := by simpa using h
    refine ⟨rfl,rfl,?_,by simp⟩
    intro b eq
    cases eq
    exact ⟨rfl,0,0,sc,v,Nat.lt_succ_self 0,rfl⟩
  · rintro (_|⟨_|k⟩) (_|j) _ _ _ _ _ h <;> simp at h
  · rintro (_|⟨_|k⟩) (_|j) _ _ _ _ h <;> simp at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact fun _ => ⟨rfl,rfl,rfl,w,some bit,List.mem_singleton_self _⟩

theorem Emits.signal {pre post : List (Access L Nat .unit)} (u : Upd) (v : Val) (op : AsyncOp)
    (left : ∀ a ∈ pre, other a) (right : ∀ a ∈ post, other a) :
    ∃ z read, Emits ⟨[[.issue op]],[pre ++ .signal (place w) u v :: post]⟩
      place [.post w u] z read := by
  refine ⟨⟨.unit,0,pre.length⟩,unused,by simp,?_,?_,?_,by simp,?_,?_,?_⟩
  · rintro (_|k) (_|j) _ _ h <;> simp at h
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h
  · intro x b h
    obtain ⟨rfl,rfl⟩ : x = w ∧ b = u := by simpa using h
    exact .signal (op := op) (v := v) rfl (by simp)
  · rintro (_|k) (_|j) _ _ _ _ _ h <;> simp at h
  · rintro (_|i) j fp s b ret y he hc
    · change (pre ++ .signal (place w) u v :: post)[j]? = some _ at he
      by_cases hj : j < pre.length
      · rw [List.getElem?_append_left hj] at he
        exact (left _ (List.mem_of_getElem? he) hc).elim
      have le := Nat.le_of_not_lt hj
      rw [List.getElem?_append_right le] at he
      cases hm : j - pre.length with
      | zero =>
        have : j = pre.length := by omega
        subst j
        simp [Access.signal] at he
        obtain ⟨_,_,rfl,_,_⟩ := he
        exact ⟨rfl,w,List.mem_singleton_self _⟩
      | succ k =>
        rw [hm, List.getElem?_cons_succ] at he
        exact (right _ (List.mem_of_getElem? he) hc).elim
    · simp at he
  · rintro (_|k) (_|j) _ _ _ _ h <;> simp at h

theorem Emits.bar {first next : List (Ev L)} {l : L}
    (atBar : place w = [l]) (h₁ : ∀ a ∈ first, separate a) (h₂ : ∀ a ∈ next, separate a)
    (n size weight : Nat) (wait : Bool) (v a : Val) :
    ∃ z read, Emits ⟨[first,next] ++ barEvs l (n, none) 0 size weight wait v a,[]⟩ place
      ([.post w (.bar (n, none) 0 size weight)] ++ if wait then [.wait w none] else []) z read := by
  refine ⟨⟨.thread,2,0⟩,⟨3,[l],.cta,.past v.phase,a⟩,?_,?_,?_,?_,?_,?_,by simp,?_⟩
  · cases wait <;> simp
  · rintro (_|⟨_|⟨_|k⟩⟩) j fp c he
    · exact (show False from h₁ _ (List.mem_of_getElem? (show first[j]? = _ from he))).elim
    · exact (show False from h₂ _ (List.mem_of_getElem? (show next[j]? = _ from he))).elim
    · cases j <;> simp [barEvs] at he
    · cases wait <;> cases k <;> cases j <;> simp [barEvs] at he
  · rintro (_|⟨_|⟨_|k⟩⟩) j fp s bit u he
    · exact (show False from h₁ _ (List.mem_of_getElem? (show first[j]? = _ from he))).elim
    · exact (show False from h₂ _ (List.mem_of_getElem? (show next[j]? = _ from he))).elim
    · cases j <;> simp [barEvs] at he
    · cases wait <;> cases k <;> cases j <;> simp [barEvs] at he
  · intro x u h
    obtain ⟨rfl,rfl⟩ : x = w ∧ u = .bar (n, none) 0 size weight := by cases wait <;> simpa using h
    rw [atBar]
    exact .own (sc := .cta) (ret := none) (v := v) rfl trivial
  · intro x t h
    cases wait with
    | false => simp at h
    | true =>
      obtain ⟨rfl,rfl⟩ : x = w ∧ t = none := by simpa using h
      rw [atBar]
      exact ⟨rfl,rfl,by simp,fun _ => ⟨2,0,.cta,n,size,weight,v,rfl,Nat.lt_succ_self 2,rfl,rfl⟩⟩
  · rintro (_|⟨_|⟨_|k⟩⟩) j fp s b ret y he hc
    · change first[j]? = some _ at he
      exact (h₁ _ (List.mem_of_getElem? he) hc).elim
    · change next[j]? = some _ at he
      exact (h₂ _ (List.mem_of_getElem? he) hc).elim
    · cases j <;> simp [barEvs] at he
      obtain ⟨_,_,rfl,_,_⟩ := he
      exact ⟨rfl,w,by simp⟩
    · cases wait <;> cases k <;> cases j <;> simp [barEvs] at he
  · rintro (_|⟨_|⟨_|k⟩⟩) j fp s b y he hc
    · change first[j]? = some _ at he
      exact (h₁ _ (List.mem_of_getElem? he) hc).elim
    · change next[j]? = some _ at he
      exact (h₂ _ (List.mem_of_getElem? he) hc).elim
    · cases j <;> simp [barEvs] at he
    · cases wait <;> cases k <;> cases j <;> simp [barEvs] at he
      obtain ⟨rfl,rfl,rfl,rfl⟩ := he
      exact ⟨rfl,rfl,rfl,w,none,by simp⟩

end Lachesis.Flow.Barriers
