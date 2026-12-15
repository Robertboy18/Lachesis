import Proofs.Kit.Barriers.Program.Participants

/-!
# Reading a phase relative to a loop counter

For each word keep the difference in seats between the actual updates
and the client's count of iterations times the size of a phase. The
difference can be negative. Check it only at cuts. Between cuts the
packet list computes the exact difference, even for partial phases.
-/

namespace Lachesis.Exec.Protocol

inductive Direction
  | send
  | wait
  deriving DecidableEq, Repr

def Action.direction : Action → Direction
  | .send .. => .send
  | .wait .. => .wait

structure Moment (W : Type) where
  word : W
  dir : Direction
  phase : Int
  deriving DecidableEq, Repr

namespace Moment

variable {W A : Type} (mode : W → Mode)

def add (offset : W → Int) (x : Moment W) : Moment W :=
  { x with phase := x.phase + offset x.word }

def read (listen : Packet W A → Bool) (x : Stamp W A) : Option (Moment W) :=
  if listen x.toPacket then some ⟨x.word,x.action.direction,x.phase⟩ else none

def units (offset : W → Int) (w : W) := offset w * (mode w).slots

variable [DecidableEq W]

def after (qs : List (Packet W A)) (d : W → Int) (w : W) : Int :=
  d w + (qs.map (Packet.paid w)).sum

def scan (listen : Packet W A → Bool) :
    List (Packet W A) → (W → Int) → List (Moment W)
  | [], _ => []
  | p :: ps, d =>
    let xs := scan listen ps (after [p] d)
    if listen p then ⟨p.word,p.action.direction,d p.word / (mode p.word).slots⟩ :: xs else xs

theorem append (listen : Packet W A → Bool) (ps qs : List (Packet W A)) (d : W → Int) :
    scan mode listen (ps ++ qs) d =
      scan mode listen ps d ++ scan mode listen qs (after ps d) := by
  induction ps generalizing d with
  | nil => simp [scan,show after ([] : List (Packet W A)) d = d by ext; simp [after]]
  | cons p ps ih =>
    have eq : after (p::ps) d = after ps (after [p] d) := by
      ext; simp [after,add_assoc]
    simp only [List.cons_append,scan,ih,eq]
    split <;> rfl

theorem shift (ok : ∀ w, (mode w).Valid) (listen : Packet W A → Bool)
    (ps : List (Packet W A)) (d offset : W → Int) :
    scan mode listen ps (fun w => d w + units mode offset w) =
      (scan mode listen ps d).map (add offset) := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    have eq : after [p] (fun w => d w + units mode offset w) =
        fun w => after [p] d w + units mode offset w := by
      ext; simp [after,add_right_comm]
    have h : 0 < ((mode p.word).slots : Int) := by exact_mod_cast Mode.valid_slots (ok _)
    simp only [scan,eq,ih]
    simp only [units,Int.add_mul_ediv_right _ _ (ne_of_gt h)]
    split <;> rfl

theorem numbered (listen : Packet W A → Bool) {T : List (Stamp W A)} (cert : Stamp.Checked mode T) :
    scan mode listen (T.map Stamp.toPacket) (fun _ => 0) = T.filterMap (read listen) := by
  suffices ∀ front tail, T = front ++ tail →
      scan mode listen (tail.map Stamp.toPacket)
        (after (front.map Stamp.toPacket) (fun _ => 0)) = tail.filterMap (read listen) by
    have init : after (([] : List (Stamp W A)).map Stamp.toPacket) (fun _ => 0) =
        (fun _ => (0 : Int)) := by ext; simp [after]
    simpa only [init] using this [] T rfl
  intro front tail
  induction tail generalizing front with
  | nil => intro _; rfl
  | cons x tail ih =>
    intro eq
    have atX : T[front.length]? = some x := by simp [eq]
    have hx := List.mem_of_getElem? atX
    obtain ⟨small,count⟩ := cert.numbered x hx
    rw [cert.index atX,eq,List.map_append,← List.length_map (f := Stamp.toPacket) (as := front),
      List.take_left] at count
    have h : after (front.map Stamp.toPacket) (fun _ => 0) x.word /
        ((mode x.word).slots : Int) = x.phase := by
      have bound : (x.start : Int) < (mode x.word).slots := by exact_mod_cast small
      simp only [after,count,Nat.cast_add,Nat.cast_mul,zero_add]
      rw [add_comm,Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) bound,zero_add]
    have step : after [x.toPacket] (after (front.map Stamp.toPacket) (fun _ => 0)) =
        after ((front ++ [x]).map Stamp.toPacket) (fun _ => 0) := by ext; simp [after]
    rw [List.map_cons,scan,step,ih _ (by simpa using eq),h,List.filterMap_cons]
    simp only [read]
    split <;> rfl

def label (x : Stamp W A) : Moment W := ⟨x.word,x.action.direction,x.phase⟩

end Moment

end Lachesis.Exec.Protocol

/-!
## Matching actual occurrences to their positions in a schedule

Two ordered lists of keys agree on every realized key when their
members agree up to each realized point. The earlier-keys assumption
must be proved even for blocked executions.
-/

namespace Lachesis.Exec.Protocol.Moment

variable {A : Type} {R : A → A → Prop} {xs ys : List A}

theorem initialSegment (asym : ∀ {x y}, R x y → ¬R y x)
    (left : xs.Pairwise R) (right : ys.Pairwise R) (sub : xs ⊆ ys)
    (closed : ∀ x ∈ xs, ∀ y ∈ ys, R y x → y ∈ xs) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self (a := x) (l := xs))
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨lo,tail⟩ := List.pairwise_cons.mp left
      obtain ⟨hi,rest⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        rcases List.mem_cons.mp hx with he | h
        · exact he
        have before := hi x h
        rcases List.mem_cons.mp (closed x List.mem_cons_self y List.mem_cons_self before) with he | h'
        · exact he.symm
        exact (asym before (lo _ h')).elim
      subst y
      refine List.cons_prefix_cons.mpr ⟨rfl,?_⟩
      apply ih tail rest
      · intro a ha
        rcases List.mem_cons.mp (sub (List.mem_cons_of_mem x ha)) with rfl | h
        · exact (asym (lo _ ha) (lo _ ha)).elim
        exact h
      intro a ha b hb lt
      rcases List.mem_cons.mp (closed _ (List.mem_cons_of_mem x ha) _ (List.mem_cons_of_mem x hb) lt)
        with rfl | h
      · exact (asym (hi _ hb) (hi _ hb)).elim
      exact h

theorem same_index (h : xs.Pairwise R) (asym : ∀ {x y}, R x y → ¬R y x)
    {i j : Nat} {x} (a : xs[i]? = some x) (b : xs[j]? = some x) : i = j := by
  have neq {m n : Nat} (a : xs[m]? = some x) (b : xs[n]? = some x) : ¬m < n := by
    intro lt
    obtain ⟨hm,ha⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨hn,hb⟩ := List.getElem?_eq_some_iff.mp b
    have hh := List.pairwise_iff_getElem.mp h _ _ hm hn lt
    rw [ha,hb] at hh
    exact asym hh hh
  exact Nat.le_antisymm (le_of_not_gt (neq b a)) (le_of_not_gt (neq a b))

end Lachesis.Exec.Protocol.Moment

/-! ## Relative scans need carry values only at words used in a suffix -/

namespace Lachesis.Exec.Protocol.Moment

variable {W A : Type}

theorem scan_congr [DecidableEq W] (mode : W → Mode) (listen : Packet W A → Bool)
    (ps : List (Packet W A)) {d e : W → Int} (h : ∀ p ∈ ps, d p.word = e p.word) :
    scan mode listen ps d = scan mode listen ps e := by
  induction ps generalizing d e with
  | nil => rfl
  | cons p ps ih =>
    have he : ∀ x ∈ ps, after [p] d x.word = after [p] e x.word := by
      intro x hx
      rw [after,after,h _ (List.mem_cons_of_mem _ hx)]
    rw [scan,scan,ih he,h _ List.mem_cons_self]

end Lachesis.Exec.Protocol.Moment

/-! ## Position of a stamp contributing at most once on a lane -/

namespace Lachesis.Exec.Protocol.Moment

open Flow.Barriers

variable {W A B : Type} {T : List (Stamp W A)} {mode : W → Mode}
  {l : Packet W A → Bool} {f : Packet W A → List B}
  {x : Stamp W A} {j : Nat}

theorem filtered (cert : Stamp.Checked mode T)
    (len : ∀ p ∈ T, (f p.toPacket).length = (l p.toPacket).toNat)
    (hit : (T.filter (l ∘ Stamp.toPacket))[j]? = some x) :
    j = offset (T.map Stamp.toPacket) f x.rank := by
  let lane (z : Stamp W A) := if l z.toPacket then [z] else []
  have sel (xs : List (Stamp W A)) : xs.filter (l ∘ Stamp.toPacket) = xs.flatMap lane := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.filter_cons,Function.comp_apply,lane,List.flatMap_cons,ih]
      split <;> rfl
  have length (xs : List (Stamp W A)) (mem : xs ⊆ T) :
      (xs.flatMap lane).length = ((xs.map Stamp.toPacket).flatMap f).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
        ih (List.Subset.trans (List.subset_cons_of_subset _ (by exact List.Subset.refl xs)) mem),
        len _ (mem List.mem_cons_self)]
      simp only [lane]
      split <;> simp_all only [Bool.toNat_true,Bool.toNat_false,List.length_cons,List.length_nil,
        Bool.not_eq_true]
  rw [sel] at hit
  obtain ⟨i,y,k,hy,hyx,eq⟩ := offset.find hit
  simp only [lane] at hyx
  split at hyx <;> try contradiction
  cases k <;> try contradiction
  obtain rfl := Option.some.inj hyx
  rw [eq,Nat.add_zero,cert.index hy,offset,offset,← List.map_take]
  exact length _ (List.take_subset ..)

end Lachesis.Exec.Protocol.Moment
