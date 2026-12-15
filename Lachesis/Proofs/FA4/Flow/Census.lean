import Proofs.FA4.Flow.Paths
import Proofs.FA4.Warp.ProgressPoints

/-!
# Which warp meetings are mandatory

A representative path gives a reference list of mandatory meetings at each stage of each warp. The inspection compares every path against the list. For the two optional sequences it checks that any instruction in the sequence entails the whole sequence and its vote. No inference about other lanes' branch outcomes is needed here.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

def calls (code : Array Line) (l : Log) : List Nat :=
  (l.map Prod.fst).filter fun pc => !decide (optional pc) && (code[pc]?).any (·.2.mask.isSome)

abbrev Census := List ((Nat × Stage) × List Nat)

def census (code : Array Line) : Census :=
  (List.range 16).flatMap fun w => (stages (32*w)).map fun s =>
    ((w,s), ((checkPath code (setup code (32*w)) ⟨s,32*w,false,0,0,false⟩ false false false).map fun p =>
      calls code p.log).getD [])

def block (ps : List Nat) (lo hi : Nat) : Bool :=
  let part := ps.filter (fun n => lo ≤ n && n < hi)
  part.isEmpty || (ps.contains (lo-3) && part == List.range' lo (hi-lo))

def closeVote (n : Nat) : Bool := (3565 ≤ n && n < 3568) || (3790 ≤ n && n < 3793)

def meetCheck (code : Array Line) (table : Census) : Check := fun a l =>
  let ps := l.map Prod.fst
  calls code l == (table.lookup (a.t/32,a.stage)).getD [] &&
  block ps 3568 3784 && block ps 3793 4013 &&
  ps.all (fun n => !closeVote n || ps.any (fun m => n < m))

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t u : Thread ℓ} {p q : Point} {inspect : Inspection} {f : Profile ℓ runs} {table : Census}
  {s : Slice} {l : Log} {pc : Nat} {a : Frame} {code : Array Line}

private theorem calls_iff :
    pc ∈ calls d.body.toArray l ↔ pc ∈ l.map Prod.fst ∧ ¬ optional pc ∧ Meeting d pc := by
  simp [calls,Meeting]

private theorem block_mem {ps : List Nat} {lo hi : Nat} (h : block ps lo hi) (hm : pc ∈ ps)
    (hpc : lo ≤ pc ∧ pc < hi) : lo-3 ∈ ps ∧ ∀ j, lo ≤ j → j < hi → j ∈ ps := by
  have hh : pc ∈ ps.filter (fun n => lo ≤ n && n < hi) := by simp [hm,hpc]
  simp only [block,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  rcases h with h | ⟨hv,h⟩
  · exact absurd h (List.ne_nil_of_mem hh)
  refine ⟨hv, fun j hj hj' => ?_⟩
  have hmem : j ∈ List.range' lo (hi-lo) := by
    simp only [List.mem_range',Nat.one_mul]
    exact ⟨j-lo,by omega,by omega⟩
  rw [← h] at hmem
  exact (List.mem_filter.mp hmem).1

private theorem optional_mem (h : meetCheck code table a l) (hm : pc ∈ l.map Prod.fst)
    (ho : optional pc) :
    (if pc < 3784 then 3565 else 3790) ∈ l.map Prod.fst ∧
    ∀ j, optional j → (pc < 3784 ↔ j < 3784) → j ∈ l.map Prod.fst := by
  simp only [meetCheck,Bool.and_eq_true] at h
  rcases ho with h' | h'
  · obtain ⟨h₁,h₂⟩ := block_mem h.1.1.2 hm h'
    rw [ite_eq_left h'.2]
    exact ⟨h₁,fun j hj he => h₂ j (by unfold optional at hj; omega) (he.mp h'.2)⟩
  · obtain ⟨h₁,h₂⟩ := block_mem h.1.2 hm h'
    rw [ite_eq_right (by omega)]
    refine ⟨h₁,fun j hj he => ?_⟩
    unfold optional at hj
    exact h₂ j (by omega) (by omega)

private theorem later_mem (h : meetCheck code table a l) (hm : pc ∈ l.map Prod.fst)
    (ho : (3565 ≤ pc ∧ pc < 3568) ∨ (3790 ≤ pc ∧ pc < 3793)) :
    ∃ j ∈ l.map Prod.fst, pc < j := by
  simp only [meetCheck,Bool.and_eq_true] at h
  have hclose : closeVote pc := by simpa [closeVote] using ho
  simpa [hclose] using List.all_eq_true.mp h.2 pc hm

theorem Listed.mem (h : Listed d f t s l) (hm : pc ∈ l.map Prod.fst) : f.Prior d t (s.pos pc) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  exact h z hz

private theorem same_slice (h : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hc : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) : s.Valid (passes ℓ u.1) (keys ℓ) u.2 := by
  rw [hc]
  simp only [Slice.Valid,multi,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  omega

private theorem mandatory (h : Book inspect d f) (ht : Checks inspect d (meetCheck d.body.toArray table))
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hl : meetCheck d.body.toArray table (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l)
    (hm : pc ∈ l.map Prod.fst) (hp : Meeting d pc) (ho : ¬ optional pc)
    (hc : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) : f.Prior d u (s.pos pc) := by
  obtain ⟨l',hl',hv⟩ := h.visit ht u s (same_slice hs hc hw)
  have he : calls d.body.toArray l = calls d.body.toArray l' := by
    simp only [meetCheck,Bool.and_eq_true,beq_iff_eq,Slice.frame,hc,hw] at hl hl'
    exact hl.1.1.1.trans hl'.1.1.1.symm
  apply hv.mem
  have hh := (calls_iff (l := l)).mpr ⟨hm,ho,hp⟩
  rw [he] at hh
  exact (calls_iff.mp hh).1

private theorem reached (h : Book inspect d f) (ht : Checks inspect d (meetCheck d.body.toArray table))
    (hp : f.reached t p) :
    ∃ (s : Slice) (l : Log) (pc : Nat), p = s.pos pc ∧ s.Valid (passes ℓ t.1) (keys ℓ) t.2 ∧
      meetCheck d.body.toArray table (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l ∧
      Listed d f t s l ∧ pc ∈ l.map Prod.fst := by
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨x,b,hb⟩ := h.pages t
  obtain ⟨s,l,pc,c,hs,⟨_,_,_,hl⟩,hm,hc,he,-⟩ := hb.casesAt hi
  exact ⟨s,l,pc,he,hs,ht hl,hm,List.mem_map.mpr ⟨_,hc,rfl⟩⟩

theorem Book.progress (h : Book inspect d f) (ht : Checks inspect d (meetCheck d.body.toArray table)) :
    ProgressPoints d f := by
  constructor
  · intro t
    obtain ⟨x,b,hb⟩ := h.pages t
    exact ⟨x,fun {i} hi => by rw [hb.position]; exact hb.route.pc hi,fun hx => (hb.exit hx).1⟩
  · intro t u p hp hmeet ho hc hw
    obtain ⟨s,l,pc,rfl,hs,hl,_,hm⟩ := reached h ht hp
    exact mandatory h ht hs hl hm hmeet ho hc hw
  · intro t p hp ho
    obtain ⟨s,l,pc,rfl,_,hl,hv,hm⟩ := reached h ht hp
    exact hv.mem (optional_mem hl hm ho).1
  · rintro t p ⟨o,j,y⟩ hp ho hq he
    obtain ⟨s,l,pc,rfl,_,hl,hv,hm⟩ := reached h ht hp
    simp only [voteP,Slice.pos,Point.mk.injEq] at he
    obtain ⟨rfl,rfl,he⟩ := he
    change optional y at hq
    apply hv.mem (pc := y)
    apply (optional_mem hl hm ho).2 y hq
    by_cases hp : pc < 3784 <;> by_cases hy : y < 3784 <;> simp [hp,hy] at he ⊢
  · intro t i hi ho
    have hi' := Nat.lt_of_succ_lt hi
    obtain ⟨s,l,pc,he,_,hl,hv,hm⟩ := reached h ht (t := t) (p := f.pos t i) ⟨i,hi',rfl⟩
    rw [he] at ho ⊢
    obtain ⟨j,hj,hlater⟩ := later_mem hl hm ho
    have hle : ¬ s.pos j < f.pos t (i+1) := by
      intro hy
      obtain ⟨k,hk,hkj⟩ := (hv.mem hj).prior hi hy
      have hh : f.pos t i < f.pos t k := by
        rw [he,hkj]
        exact .inr ⟨rfl,.inr ⟨rfl,hlater⟩⟩
      have := (f.lt hi' (lt_trans hk hi)).mp hh
      omega
    have hx := f.mono hi (Nat.lt_succ_self i)
    rw [he] at hx
    change ¬Point.Lt _ _ at hle
    change Point.Lt _ _ at hx
    simp only [Point.Lt,Slice.pos] at *
    omega

end Lachesis.FA4.Cut
