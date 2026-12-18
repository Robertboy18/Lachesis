import Proofs.Kit.Barriers.Program.Generate
import Proofs.Kit.Barriers.Phase.Seats

/-!
# The contributors to a packet

A role has a finite list of lanes. A full-warp election picks one member.
The operand check covers both cases for each lane. Check separately that
the projected copies number exactly the seats promised by a packet, for
*any* elected member. A participant may give several adjacent copies.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

structure Crew (Q : Type) where
  roles : Nat
  size : Nat → Nat
  lane : Nat → Nat → Bool → Lane Q

namespace Crew

variable {Q : Type} (c : Crew Q) (p : Packet LocalWord Nat)

def members (a : Nat) := List.range (c.size a)

def cases (a : Nat) :=
  (c.members a).flatMap fun i => [false,true].map (c.lane a i)

def lanes := (List.range c.roles).flatMap c.cases

def leads := (List.range c.roles).map fun a => c.lane a 0 true

def valid : Bool :=
  (List.range c.roles).all fun a =>
    0 < c.size a && (c.cases a).all (fun l => l.role == a)

def localPulses (win i : Nat) :=
  let l := c.lane p.role i (i == win)
  project [p] l.role l.seats

/-- The local index is the occurrence number in one lane's projection
of the packet. Build the inverse by enumeration, even for a subset. -/
def participants (win : Nat) : List (Nat × Nat) :=
  (c.members p.role).flatMap fun i =>
    (List.range (c.localPulses p win i).length).map (i,·)

def fits : Bool :=
  p.role < c.roles && match p.action with
  | .wait _ => true
  | .send n u => (c.members p.role).all fun k =>
    (c.participants p k).length == n &&
      -- A named return takes its ticket from this lane's own arrival.
      (if u matches .bar .. then
        (c.members p.role).all fun i => 0 < (c.localPulses p k i).length
      else true)

theorem mem_case {a i : Nat} (hi : i < c.size a) (won : Bool) :
    c.lane a i won ∈ c.cases a :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨won,by cases won <;> simp,rfl⟩⟩

theorem member {a i : Nat} (ha : a < c.roles) (hi : i < c.size a) (won : Bool) :
    c.lane a i won ∈ c.lanes :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,c.mem_case hi won⟩

theorem role (v : c.valid) {a i : Nat} (ha : a < c.roles) (hi : i < c.size a) (won : Bool) :
    (c.lane a i won).role = a := by
  simp only [valid,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at v
  exact (v a (List.mem_range.mpr ha)).2 _ (c.mem_case hi won)

theorem fits.role_lt (h : c.fits p) : p.role < c.roles :=
  by simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1

theorem fits.count (h : c.fits p) {n u} (hs : p.action = .send n u)
    {k : Nat} (hk : k < c.size p.role) : (c.participants p k).length = n := by
  simp only [fits,hs,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  exact (h.2 k (List.mem_range.mpr hk)).1

theorem fits.bar {count name size k i : Nat} (h : c.fits p)
    (hs : p.action = .send count (.bar (name, none) 0 size 1))
    (hk : k < c.size p.role) (hi : i < c.size p.role) :
    0 < (c.localPulses p k i).length := by
  simp only [fits,hs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,ite_true] at h
  exact (h.2 k (List.mem_range.mpr hk)).2 i (List.mem_range.mpr hi)

theorem participants_mem (win i j : Nat) : (i,j) ∈ c.participants p win ↔
    i < c.size p.role ∧ j < (c.localPulses p win i).length := by
  simp [participants,members]

theorem unique (win : Nat) : (c.participants p win).Nodup := by
  rw [participants,List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ ne => List.disjoint_left.mpr fun z a b => ?_
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,_,eq⟩ := List.mem_map.mp b
  exact ne (congrArg Prod.fst eq.symm)

end Crew

end Lachesis.Flow.Barriers

/-!
## Coordinates of a contributing event

A historical stamp has the starting index in one phase. Subtract it to
find an occurrence in the checked projection, or run the same lookup
backwards. No client-provided inverse, epoch or seat formula.
-/

namespace Lachesis.Flow.Barriers.Crew

open Exec.Protocol

variable {Q : Type} (c : Crew Q) (win : Nat → Nat)
  {x y : Stamp LocalWord Nat} {i j k l : Nat}

def lookup (x : Stamp LocalWord Nat) (k : Nat) : Option (Nat × Nat) :=
  (c.participants x.toPacket (win x.role))[k - x.start]?

theorem distinct (hk : x.covers k) (hl : x.covers l) (h : c.lookup win x k = some (i,j))
    (h' : c.lookup win x l = some (i,j)) : k = l := by
  have he := ((c.unique x.toPacket (win x.role)).getElem?_inj
    (List.getElem?_eq_some_iff.mp h).1).mp (h.trans h'.symm)
  unfold Stamp.covers at *
  omega

theorem local_hit (h : c.lookup win x k = some (i,j)) :
    i < c.size x.role ∧ j < (c.localPulses x.toPacket (win x.role) i).length :=
  (c.participants_mem _ _ _ _).mp (List.mem_of_getElem? h)

theorem length_eq (hf : c.fits x.toPacket) (hw : win x.role < c.size x.role)
    (hu : 0 < x.width) : (c.participants x.toPacket (win x.role)).length = x.width := by
  rcases x with ⟨⟨w,a,_|_⟩,_,_,_⟩
  · exact fits.count c _ hf rfl hw
  · contradiction

theorem total (hf : c.fits x.toPacket) (hw : win x.role < c.size x.role)
    (hk : x.covers k) : ∃ i j, c.lookup win x k = some (i,j) := by
  let ps := c.participants x.toPacket (win x.role)
  have lt : k - x.start < ps.length := by
    rw [show ps.length = x.width from c.length_eq win hf hw hk.positive]
    unfold Stamp.covers at hk
    omega
  exact ⟨_,_,List.getElem?_eq_getElem lt⟩

theorem locate (hf : c.fits x.toPacket) (hw : win x.role < c.size x.role)
    (hu : 0 < x.width) (hi : i < c.size x.role)
    (hj : j < (c.localPulses x.toPacket (win x.role) i).length) :
    ∃! k, x.covers k ∧ c.lookup win x k = some (i,j) := by
  obtain ⟨pos,hp⟩ := List.mem_iff_getElem?.mp ((c.participants_mem _ _ _ _).mpr ⟨hi,hj⟩)
  have hpos := (List.getElem?_eq_some_iff.mp hp).1
  rw [c.length_eq win hf hw hu] at hpos
  have hk : x.covers (x.start + pos) := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hpos _⟩
  have he : c.lookup win x (x.start + pos) = some (i,j) := by simpa [lookup] using hp
  exact ⟨_,⟨hk,he⟩,fun _ h => c.distinct win h.1 hk h.2 he⟩

end Lachesis.Flow.Barriers.Crew

/-!
## Offsets for the projection of a list

The same indexing works for packets becoming a lane's pulses and for
individual instruction records becoming those same pulses. A step may
give no pulses, one, or several.
-/

namespace Lachesis.Flow.Barriers

variable {A B : Type} {xs : List A} {f : A → List B} {x : A} {y : B}
  {i j k m n : Nat}

def offset (xs : List A) (f : A → List B) (i : Nat) :=
  ((xs.take i).flatMap f).length

@[simp] theorem offset_zero : offset xs f 0 = 0 := by simp [offset]
@[simp] theorem offset_succ : offset (x::xs) f (i+1) = (f x).length + offset xs f i := by
  simp [offset]

theorem offset.get (hi : xs[i]? = some x) (hj : (f x)[j]? = some y) :
    (xs.flatMap f)[offset xs f i+j]? = some y := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      rw [offset_zero,Nat.zero_add,List.flatMap_cons,
          List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    | succ i =>
      rw [offset_succ,Nat.add_assoc,List.flatMap_cons,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih hi

theorem offset.find (h : (xs.flatMap f)[n]? = some y) :
    ∃ i x j, xs[i]? = some x ∧ (f x)[j]? = some y ∧ n = offset xs f i+j := by
  induction xs generalizing n with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.flatMap_cons] at h
    by_cases hn : n < (f a).length
    · rw [List.getElem?_append_left hn] at h
      exact ⟨0,a,n,rfl,h,by simp⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at h
    obtain ⟨i,x,j,hi,hj,eq⟩ := ih h
    exact ⟨i+1,x,j,hi,hj,by rw [offset_succ]; omega⟩

theorem offset.lt (hi : xs[i]? = some x) (hj : j < (f x).length) (lt : i < k) :
    offset xs f i+j < offset xs f k := by
  induction xs generalizing i k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hi
        rw [offset_zero,offset_succ]
        omega
      | succ i =>
        rw [offset_succ,offset_succ,Nat.add_assoc]
        exact Nat.add_lt_add_left (ih hi (Nat.lt_of_succ_lt_succ lt)) _

theorem offset.inj {z : A} (hi : xs[i]? = some x) (hj : j < (f x).length)
    (hk : xs[k]? = some z) (hm : m < (f z).length)
    (eq : offset xs f i+j = offset xs f k+m) : i = k ∧ j = m := by
  rcases Nat.lt_trichotomy i k with lt | rfl | gt
  · have := offset.lt hi hj lt; omega
  · exact ⟨rfl,Nat.add_left_cancel eq⟩
  · have := offset.lt hk hm gt; omega

theorem offset.skip (le : i ≤ k) (gap : ∀ n y, xs[n]? = some y → i ≤ n → n < k → f y = []) :
    offset xs f i = offset xs f k := by
  induction xs generalizing i k with
  | nil => simp [offset]
  | cons x xs ih =>
    cases k with
    | zero => rw [Nat.eq_zero_of_le_zero le]
    | succ k =>
      cases i with
      | zero =>
        rw [offset_zero,offset_succ,gap 0 x rfl le_rfl (Nat.succ_pos _)]
        simpa using ih (Nat.zero_le k) (fun n y h _ lt => gap (n+1) y h (Nat.zero_le _) (by omega))
      | succ i =>
        rw [offset_succ,offset_succ,ih (Nat.le_of_succ_le_succ le)
          (fun n y h lo lt => gap (n+1) y h (by omega) (by omega))]

theorem offset.next (hi : xs[i]? = some x) :
    offset xs f (i+1) = offset xs f i + (f x).length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y xs ih =>
    cases i with
    | zero => cases hi; simp
    | succ i => rw [offset_succ,offset_succ,ih hi,Nat.add_assoc]

end Lachesis.Flow.Barriers

/-!
## Packet coordinates in a lane's actual prefix

Expand each packet just for this lane. Its position is the number of
signals in preceding packets plus the copy within this one. Recover
the inverse by splitting a variable-length concatenation.
-/

namespace Lachesis.Flow.Barriers.Crew

open Exec.Protocol

variable {Q : Type} (c : Crew Q) (win : Nat → Nat) (code : EventList)

def portion (a i : Nat) (p : Packet LocalWord Nat) : List Pulse :=
  let l := c.lane a i (i == win a)
  project [p] l.role l.seats

def pos (x : Stamp LocalWord Nat) (i j : Nat) :=
  offset code (c.portion win x.role i) x.rank + j

theorem flat (a i : Nat) :
    code.flatMap (c.portion win a i) =
      let l := c.lane a i (i == win a); project code l.role l.seats := by
  unfold portion
  simp [project]

structure Indexed (mode : LocalWord → Mode) (T : List (Stamp LocalWord Nat)) : Prop where
  cert : Stamp.Checked mode T
  eq : T.map Stamp.toPacket = code
  valid : c.valid
  fits : ∀ x ∈ T, c.fits x.toPacket
  winner : ∀ a, a < c.roles → win a < c.size a

namespace Indexed

variable {c win code} {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {x y q : Stamp LocalWord Nat} {i j k a m : Nat}
  (D : c.Indexed win code mode T)

include D

theorem stamped (hx : x ∈ T) : T[x.rank]? = some x := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  rwa [D.cert.index hi]

theorem entry (hx : x ∈ T) : code[x.rank]? = some x.toPacket := by
  rw [← D.eq,List.getElem?_map,D.stamped hx]
  rfl

theorem role (hx : x ∈ T) (hi : i < c.size x.role) :
    (c.lane x.role i (i == win x.role)).role = x.role :=
  c.role D.valid (fits.role_lt _ _ (D.fits _ hx)) hi _

theorem earlier (hx : x ∈ T) (hj : j < (c.localPulses x.toPacket (win x.role) i).length)
    (hr : x.role = y.role) (lt : x.rank < y.rank) :
    c.pos win code x i j < c.pos win code y i k := by
  unfold pos
  rw [← hr]
  exact Nat.lt_of_lt_of_le (offset.lt (f := c.portion win x.role i) (D.entry hx) hj lt)
    (Nat.le_add_right _ _)

theorem same (hx : x ∈ T) (hy : y ∈ T) (he : x.rank = y.rank) : x = y := by
  apply Option.some.inj
  rw [← D.stamped hx,← D.stamped hy,he]

theorem unique (hx : x ∈ T) (hy : y ∈ T)
    (hj : j < (c.localPulses x.toPacket (win x.role) i).length)
    (hk : k < (c.localPulses y.toPacket (win y.role) i).length)
    (hr : x.role = y.role) (he : c.pos win code x i j = c.pos win code y i k) : x = y ∧ j = k := by
  rcases Nat.lt_trichotomy x.rank y.rank with lt | eq | gt
  · exact ((D.earlier hx hj hr lt).ne he).elim
  · obtain rfl := D.same hx hy eq
    exact ⟨rfl,Nat.add_left_cancel he⟩
  exact ((D.earlier hy hk hr.symm gt).ne he.symm).elim

theorem waiting {t} (hq : q ∈ T) (hi : i < c.size q.role) (ha : q.action = .wait t) :
    (code.flatMap (c.portion win q.role i))[c.pos win code q i 0]? = some (.wait q.word t) ∧
    0 < (c.localPulses q.toPacket (win q.role) i).length := by
  have h : c.portion win q.role i q.toPacket = [.wait q.word t] := by
    simp [portion,project,D.role hq hi,ha]
  exact ⟨offset.get (D.entry hq) (by rw [h]; rfl),
    show 0 < (c.portion win q.role i q.toPacket).length by rw [h]; exact Nat.zero_lt_succ _⟩

theorem sending {u n} (hx : x ∈ T) (hi : i < c.size x.role) (hs : x.action = .send n u)
    (hj : j < (c.localPulses x.toPacket (win x.role) i).length) :
    (code.flatMap (c.portion win x.role i))[c.pos win code x i j]? = some (.post x.word u) := by
  apply offset.get (D.entry hx)
  change j < (c.portion win x.role i x.toPacket).length at hj
  simp [portion,project,D.role hx hi,hs] at hj ⊢
  rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_replicate]

theorem from_post {w u} (ha : a < c.roles) (hi : i < c.size a)
    (he : (code.flatMap (c.portion win a i))[m]? = some (.post w u)) :
    ∃ x ∈ T, x.role = a ∧ 0 < x.width ∧ ∃ j,
      j < (c.localPulses x.toPacket (win x.role) i).length ∧ m = c.pos win code x i j := by
  obtain ⟨n,p,j,hp,hj,eq⟩ := offset.find he
  rw [← D.eq,List.getElem?_map] at hp
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hp
  have h := List.mem_of_getElem? hx
  have hrole := c.role D.valid ha hi (i == win a)
  have hr : x.role = a := by
    by_contra hn
    simp [portion,project,hrole,hn] at hj
  subst a
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨x,h,rfl,?_,j,bound,by rw [pos,D.cert.index hx,eq]⟩
  cases hs : x.action with
  | wait t =>
    have := List.mem_of_getElem? hj
    simp [portion,project,hrole,hs] at this
  | send n v =>
    have hp := List.length_pos_of_mem ((c.participants_mem x.toPacket (win x.role) i j).mpr ⟨hi,bound⟩)
    rw [fits.count _ _ (D.fits _ h) hs (D.winner _ ha)] at hp
    simpa [Stamp.width,hs] using hp

/-- For a named wait the preceding pulse is in the packet whose
ticket supplied its phase. -/
theorem named (hq : q ∈ T) (hi : i < c.size q.role) (hw : q.action = .wait none)
    (prev : Stamp.Previous T x q) :
    ∃ j, j < (c.localPulses x.toPacket (win x.role) i).length ∧
      c.pos win code x i j + 1 = c.pos win code q i 0 := by
  have hx := prev.member
  have hr := prev.role
  have hit := D.cert.update hx (Stamp.covers.left prev.nonempty)
  have named : (mode q.word).named := by
    have := D.cert.test hq hw
    split at this <;> first | assumption | contradiction
  rw [prev.word] at hit
  have hp : 0 < (c.localPulses x.toPacket (win x.role) i).length := by
    have hf := D.fits _ hx
    cases hm : mode q.word <;> rw [hm] at named hit <;> try contradiction
    exact fits.bar _ _ hf hit (D.winner _ (fits.role_lt _ _ hf)) (hr.symm ▸ hi)
  let f := c.portion win q.role i
  have hx' : 0 < (f x.toPacket).length := by unfold f; rw [← hr]; exact hp
  let start := offset code f x.rank
  let stop := offset code f q.rank
  have same : stop = start + (f x.toPacket).length := by
    rw [show stop = offset code f (x.rank+1) from ?_,offset.next (D.entry hx)]
    symm
    apply offset.skip prev.earlier
    intro n u hu lt le
    rw [← D.eq,List.getElem?_map] at hu
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hu
    have hn : y.role ≠ q.role := by
      intro eq
      have hl := prev.last y (List.mem_of_getElem? hy) eq (by rwa [D.cert.index hy])
      rw [D.cert.index hy] at hl
      omega
    simp [f,portion,project,D.role hq hi,hn]
  refine ⟨(f x.toPacket).length-1,?_,?_⟩
  · have hlt : (f x.toPacket).length-1 < (f x.toPacket).length := by omega
    change (f x.toPacket).length-1 < (c.portion win x.role i x.toPacket).length
    rw [hr]
    exact hlt
  · unfold pos
    rw [hr]
    change start + ((f x.toPacket).length-1) + 1 = stop + 0
    omega

end Indexed

end Lachesis.Flow.Barriers.Crew
