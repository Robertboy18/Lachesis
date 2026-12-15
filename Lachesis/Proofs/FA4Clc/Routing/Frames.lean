import Proofs.FA4Clc.Routing.Catalog
import Proofs.FA4Clc.Routing.Turns

/-!
# A lane's positions and phases on one edge

Expand a PC into one direction per contact. A named sync becomes two
entries in order. The edge check compares these directions with the lane
projection and tests every advertised data label against both the actual
instruction and the corresponding positions of the schedule.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow Flow.Barriers Front
open FA4 (Point)

def positions (t : Nat) (won masked : Bool) (q r : Cut) : List Point :=
  (if q = .boot then (prologue (t/32)).map (Point.mk 0 0) else []) ++
    (commands t won masked q r).map (Point.mk 1 0)

def accesses (code : Array Flow.Line) (pc : Nat) : List Direction :=
  ((code[pc]?).map fun line => directions line.2).getD []

def expand (code : Array Flow.Line) (ps : List Point) : List (Point × Direction) :=
  ps.flatMap fun p => (accesses code p.pc).map (p,·)

def pair (xs : List (Point × Direction)) (ms : List (Moment LocalWord)) :=
  (xs.map Prod.fst).zip ms

def profileAt (g : Schedule Cut LocalWord Nat) (t : Nat) (won : Bool) (q r : Cut) :=
  Moment.scan g.mode (listen t won) (g.between q r) (residual q)

def present (code : Array Flow.Line) (table : List (Point × Moment LocalWord))
    (p : Point) (x : FA4.Site × Int) : Bool :=
  ((code[p.pc]?).any fun (mask,i) => mask.isNone && accepts x.1 i) &&
    (stamps x.1).all fun m => decide ((p,Moment.add (fun _ => x.2) m) ∈ table)

instance : DecidableRel earlier := fun _ _ => by unfold earlier; infer_instance

def matchesEdge (code : Array Flow.Line) (g : Schedule Cut LocalWord Nat)
    (t : Nat) (won masked : Bool) (q r : Cut) : Bool :=
  let ps := positions t won masked q r
  let xs := expand code ps
  let ms := profileAt g t won q r
  let table := pair xs ms
  decide (xs.Pairwise earlier) &&
    xs.map Prod.snd == ms.map Moment.dir &&
    ps.all fun p =>
      match catalog (t/32) (residue q) p.pc with
      | none => true
      | some x => present code table p x

/-- Within a warp only lane zero has an extra duty on the CLC channel.
The election is checked independently for both classes of lane. -/
def representatives := (List.range 16).flatMap fun a => [32*a,32*a+1]

def calibrated (d : KDecoded) (g : Schedule Cut LocalWord Nat) : Bool :=
  let code := d.body.toArray
  states.all fun q => (Proof.next q).all fun r =>
    representatives.all fun t => [false,true].all fun won =>
      [false,true].all fun masked => matchesEdge code g t won masked q r

variable {d : KDecoded} {g : Schedule Cut LocalWord Nat} {t : Nat} {won masked : Bool}
  {q r : Cut} {p : Point} {y : Direction}

theorem calibrated.edge (h : calibrated d g) (tlt : t < 512)
    (hq : q ∈ states) (hr : r ∈ Proof.next q) (won masked : Bool) :
    matchesEdge d.body.toArray g t won masked q r := by
  let u := 32*(t/32) + if t%32 = 0 then 0 else 1
  have mem : u ∈ representatives := by
    refine List.mem_flatMap.mpr ⟨t/32,List.mem_range.mpr (by omega),?_⟩
    unfold u
    split <;> simp
  have a : u/32 = t/32 := by unfold u; split <;> omega
  have b : (u%32 == 0) = (t%32 == 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    unfold u
    split <;> omega
  have pos : positions u won masked q r = positions t won masked q r := by
    cases q <;> cases r <;> simp only [positions,commands,a,b]
  have elect : listen u won = listen t won := by
    funext p
    simp only [listen,seatCount,a,b]
  simp only [calibrated,List.all_eq_true] at h
  have ok := h q hq r hr u mem won (by cases won <;> simp) masked (by cases masked <;> simp)
  simpa only [matchesEdge,profileAt,elect,pos,a] using ok

theorem mem_expand {code : Array Flow.Line} {ps : List Point} :
    (p,y) ∈ expand code ps ↔ p ∈ ps ∧ y ∈ accesses code p.pc := by
  constructor
  · intro h
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨ha,hv⟩
  rintro ⟨hp,hy⟩
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem paired {xs : List (Point × Direction)} {ms : List (Moment LocalWord)}
    (agree : xs.map Prod.snd = ms.map Moment.dir) :
    (pair xs ms).map Prod.snd = ms ∧ keys (pair xs ms) = xs := by
  induction xs generalizing ms with
  | nil => cases ms <;> simp_all [pair,keys]
  | cons a xs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨e,rest⟩ := List.cons.inj agree
      obtain ⟨time,atPC⟩ := ih rest
      change ((a.1,m)::pair xs ms).map Prod.snd = _ ∧ keys ((a.1,m)::pair xs ms) = _
      rw [List.map_cons,time]
      change _ ∧ (a.1,m.dir) :: keys (pair xs ms) = _
      rw [atPC,← e]
      exact ⟨rfl,rfl⟩

theorem matchesEdge.correct (ok : matchesEdge d.body.toArray g t won masked q r) :
    let ps := positions t won masked q r
    let xs := expand d.body.toArray ps
    let ms := profileAt g t won q r
    let table := pair xs ms
    xs.Pairwise earlier ∧ table.map Prod.snd = ms ∧ keys table = xs ∧
    ∀ p ∈ ps, ∀ x, catalog (t/32) (residue q) p.pc = some x →
      named d p.pc x.1 ∧ ∀ m ∈ stamps x.1, (p,Moment.add (fun _ => x.2) m) ∈ table := by
  intro ps xs ms table
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ord,dirs⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨time,atPC⟩ := paired (xs := xs) (ms := ms) (eq_of_beq dirs)
  refine ⟨of_decide_eq_true ord,time,atPC,?_⟩
  intro p hp x hit
  have test := List.all_eq_true.mp all p hp
  rw [hit] at test
  simpa only [present,named,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.getElem?_toArray] using test

end Lachesis.FA4Clc.Proof.Routing
