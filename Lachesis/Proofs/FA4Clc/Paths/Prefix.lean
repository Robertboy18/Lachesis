import Proofs.Kit.Barriers.Walk.Record
import Proofs.FA4.Profile

/-!
# Placing each instruction between two observations

Read the outer and inner numbers of the most recent observation. Keep
the actual PC even where no observation was requested. A jump over any
observed site must itself land on an observed site. Thus an unfinished
lane cannot be past a required site without having executed it.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow Flow.Barriers.Walk
open FA4 (Point Profile Thread)

structure Slot where
  pt : Point
  values : Option (List Nat)

def Slot.tag (s : Slot) : Record Nat := ⟨s.pt.pc,s.values⟩

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {w : Recorder} {x : Tape e rs} {book : List Slot} {n m : Nat} {s : Slot}

def place (w : Recorder) (x : Tape e rs) (book : List Slot) (i : Nat) : Point :=
  let prev := ((book.take (w.log x (i+1)).length).reverse.headD ⟨⟨0,0,0⟩,none⟩).pt
  { prev with pc := (x.st i).pc }

structure Readout (w : Recorder) (x : Tape e rs) (book : List Slot) : Prop where
  start : w.keep (x.st 0).pc
  jump : ∀ {i}, i+1 < rs.length → w.keep (x.st (i+1)).pc = false →
    (x.st i).pc < (x.st (i+1)).pc ∧
    ∀ pc, (x.st i).pc < pc → w.keep pc → (x.st (i+1)).pc < pc
  marked : ∀ s ∈ book, w.keep s.pt.pc
  order : book.Pairwise (fun u v => u.pt < v.pt)
  records : w.log x rs.length <+: book.map Slot.tag
  exit : Exited e (x.st rs.length) → w.log x rs.length = book.map Slot.tag

namespace Readout

variable (h : Readout w x book)

private theorem sublog (w : Recorder) (x : Tape e rs) (i j : Nat) (le : i ≤ j) :
    w.log x i <+: w.log x j := by
  induction j,le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => rw [Recorder.log]; exact ih.trans (List.prefix_append ..)

private def SeenBy (w : Recorder) (x : Tape e rs) (book : List Slot) (n : Nat) (s : Slot) :=
  ∃ j, j ≤ n ∧ place w x book j = s.pt ∧ w.sample e (x.st j) = some s.tag

private def Divided (w : Recorder) (x : Tape e rs) (book : List Slot) (n : Nat) :=
  ∃ l r, book = l ++ r ∧ w.log x (n+1) = l.map Slot.tag ∧
    (∀ s ∈ l, SeenBy w x book n s) ∧
    (∀ s ∈ r, place w x book n < s.pt) ∧
    (∀ i, n = i+1 → place w x book i < place w x book n)

include h

private theorem at_mark {l r : List Slot} (hi : n < rs.length)
    (prev : book = l ++ r) (past : w.log x n = l.map Slot.tag)
    (take : w.keep (x.st n).pc) :
    ∃ s tail, r = s :: tail ∧ place w x book n = s.pt ∧
      w.sample e (x.st n) = some s.tag := by
  obtain ⟨a,obs⟩ : ∃ a, w.sample e (x.st n) = some a := by simp [Recorder.sample,take]
  obtain ⟨zs,hzs⟩ := (sublog w x (n+1) rs.length hi).trans h.records
  rw [Recorder.log,obs,past,prev,List.map_append,List.append_assoc] at hzs
  have eq := List.append_cancel_left hzs
  cases r with
  | nil => contradiction
  | cons s tail =>
    have ha : a = s.tag := (List.cons.inj eq).1
    subst a
    refine ⟨s,tail,rfl,?_,obs⟩
    have len : (w.log x (n+1)).length = (l++[s]).length := by
      simp [Recorder.log,past,obs]
    have pc : (x.st n).pc = s.pt.pc := by
      simpa [Recorder.sample,take,Slot.tag] using congrArg (fun a => a.map Record.pc) obs
    have eq' : book = (l ++ [s]) ++ tail := by simp [prev]
    unfold place
    rw [len,eq',List.take_left]
    simp [pc]

private theorem splitAt (hi : n < rs.length) : Divided w x book n := by
  induction n with
  | zero =>
    obtain ⟨s,r,eq,pos,sample⟩ := h.at_mark (l := []) (r := book) hi rfl rfl h.start
    refine ⟨[s],r,eq,by simp [Recorder.log,sample],?_,?_,by simp⟩
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨0,le_rfl,pos,sample⟩
    rw [pos]
    exact (List.pairwise_cons.mp (eq ▸ h.order)).1
  | succ n ih =>
    obtain ⟨l,r,prev,past,seen,ahead,_⟩ := ih (by omega)
    have old (s) (hs : s ∈ l) : SeenBy w x book (n+1) s := by
      obtain ⟨j,hj,x,y⟩ := seen s hs
      exact ⟨j,hj.step,x,y⟩
    cases take : w.keep (x.st (n+1)).pc with
    | true =>
      obtain ⟨s,tail,rfl,pos,sample⟩ := h.at_mark hi prev past take
      refine ⟨l++[s],tail,by simp [prev],by rw [Recorder.log,past,sample]; simp,?_,?_,?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hl|hs
        · exact old u hl
        obtain rfl := List.mem_singleton.mp hs
        exact ⟨_,le_rfl,pos,sample⟩
      · rw [pos]
        have hw := h.order
        rw [prev] at hw
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hw).2.1).1
      intro i eq
      cases eq
      rw [pos]
      exact ahead s List.mem_cons_self
    | false =>
      obtain ⟨lt,skip⟩ := h.jump hi take
      have eq : w.log x (n+1+1) = w.log x (n+1) := by
        rw [Recorder.log]
        simp [Recorder.sample,take]
      have step : place w x book (n+1) =
          { place w x book n with pc := (x.st (n+1)).pc } := by
        unfold place
        rw [eq]
      refine ⟨l,r,prev,eq.trans past,old,?_,?_⟩
      · intro u hu
        have f := ahead u hu
        rw [step]
        change Point.Lt _ _ at f ⊢
        rcases f with hv|⟨ho,hv|⟨hi,le⟩⟩
        · exact .inl hv
        · exact .inr ⟨ho,.inl hv⟩
        exact .inr ⟨ho,.inr ⟨hi,skip _ le (h.marked u (by rw [prev]; exact List.mem_append_right _ hu))⟩⟩
      intro i he
      cases he
      rw [step]
      change Point.Lt _ _
      exact .inr ⟨rfl,.inr ⟨rfl,lt⟩⟩

theorem mono (hi : n < rs.length) (lt : m < n) : place w x book m < place w x book n := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,_,_,_,_,adjacent⟩ := h.splitAt hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|less
    · exact adjacent _ rfl
    exact Point.trans (ih (by omega) less) (adjacent _ rfl)

theorem visit (hi : n < rs.length) (mem : s ∈ book) (le : ¬place w x book n < s.pt) :
    ∃ j, j ≤ n ∧ place w x book j = s.pt ∧ w.sample e (x.st j) = some s.tag := by
  obtain ⟨_,_,eq,_,seen,ahead,_⟩ := h.splitAt hi
  rw [eq] at mem
  exact seen s ((List.mem_append.mp mem).resolve_right fun hr => le (ahead s hr))

theorem values (hi : n < rs.length) (mem : s ∈ book) (eq : place w x book n = s.pt) :
    w.sample e (x.st n) = some s.tag := by
  obtain ⟨j,le,hj,res⟩ := h.visit hi mem (by rw [eq]; exact Point.irrefl _)
  obtain rfl := le.eq_or_lt.resolve_right fun lt => by
    have ord := h.mono hi lt
    rw [hj,eq] at ord
    exact Point.irrefl _ ord
  exact res

theorem reached (mem : s ∈ book) (done : Exited e (x.st rs.length)) :
    ∃ j, j < rs.length ∧ place w x book j = s.pt := by
  have size := congrArg List.length (h.exit done)
  rw [List.length_map] at size
  cases len : rs.length with
  | zero =>
    rw [len,Recorder.log] at size
    have eq := List.eq_nil_of_length_eq_zero size.symm
    simp [eq] at mem
  | succ n =>
    obtain ⟨l,r,eq,past,seen,_⟩ := h.splitAt (n := n) (by omega)
    rw [len,past,eq,List.length_map,List.length_append] at size
    have nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [eq,nil,List.append_nil] at mem
    obtain ⟨j,hj,atJ,_⟩ := seen _ mem
    exact ⟨j,Nat.lt_succ_of_le hj,atJ⟩

theorem present (hi : n < rs.length) (on : w.keep (x.st n).pc) :
    ∃ v, ⟨place w x book n,v⟩ ∈ book := by
  obtain ⟨l,r,eq,log⟩ : ∃ l r, book = l ++ r ∧ w.log x n = l.map Slot.tag := by
    cases n with
    | zero => exact ⟨[],book,rfl,rfl⟩
    | succ n =>
      obtain ⟨l,r,eq,log,_⟩ := h.splitAt (n := n) (by omega)
      exact ⟨l,r,eq,log⟩
  obtain ⟨s,tail,rfl,pos,_⟩ := h.at_mark hi eq log on
  rw [pos,eq]
  exact ⟨s.values,List.mem_append_right _ List.mem_cons_self⟩

theorem adjacent (hi : n+1 < rs.length) (off : w.keep (x.st (n+1)).pc = false) :
    place w x book (n+1) = {place w x book n with pc := (x.st (n+1)).pc} ∧
      (x.st n).pc < (x.st (n+1)).pc := by
  refine ⟨?_,(h.jump hi off).1⟩
  have eq : w.log x (n+1+1) = w.log x (n+1) := by
    rw [Recorder.log]
    simp [Recorder.sample,off]
  unfold place
  rw [eq]

end Readout

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {t : Thread ℓ} {tape : Tape ((ℓ.prog d).env t) (runs t)}

theorem Readout.prior (h : Readout w tape book)
    (prefer : (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
        Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) (tape.st (runs t).length))
    (pos : f.pos t = place w tape book) (mem : s ∈ book) : f.Prior d t s.pt := by
  constructor
  · intro n hn before
    rw [pos] at before
    obtain ⟨j,hj,atJ,_⟩ := h.visit hn mem fun after =>
      Point.irrefl _ (Point.trans before after)
    refine ⟨j,hj.eq_or_lt.resolve_left ?_,by rw [pos,atJ]⟩
    rintro rfl
    rw [atJ] at before
    exact Point.irrefl _ before
  intro u hu exit
  rw [Profile.reached,pos]
  exact h.reached mem (prefer ⟨u,hu,exit⟩)

end Lachesis.FA4Clc.Proof.Paths
