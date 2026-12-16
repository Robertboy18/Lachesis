import Proofs.FA4Clc.Output.Guards
import Proofs.Kit.Value.Registers.Fallthrough

/-! # Through normalization to the requested global store

Enumerate candidate traces for each combination of half and zero-length
flag. Check every line and transfer against the decoded body, then use
the values of the predicates to identify the trace in the execution.
-/

namespace Lachesis.FA4Clc.Proof.Tail

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t} {s : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a}
  {u : Thread ℓ}

private def walk (body : Array Flow.Line) (last : Nat) (z : Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, pc =>
    if last < pc then [] else
    let next := match body[pc]? with
      | some (guard,.bra p) => if guard.isNone || (pc < 6591 && z) then p else pc+1
      | _ => pc+1
    pc :: walk body last z fuel next

structure Route where
  pcs : Array Nat
  code : List Flow.Line
  after : Nat

def route (d : KDecoded) (g : Nat) (z : Bool) : Route :=
  let body := d.body.toArray
  let last := 6592+10*g
  let ps := walk body last z (last+1-5863) 5863
  ⟨ps.toArray,ps.filterMap (fun i => body[i]?),last+1⟩

def Route.pc (D : Route) (k : Nat) := D.pcs[k]?.getD D.after
def Route.index (D : Route) (p : Nat) := D.pcs.toList.idxOf p
def Route.inputs (D : Route) := Origin.tables (fun _ => false) D.code

def Route.site (D : Route) (p : Nat) :=
  decide (D.index p < D.index 6566 ∧ D.pc (D.index p) = p)

private def check (d : KDecoded) (g : Nat) (z : Bool) :=
  let body := d.body.toArray
  let D := route d g z
  let cs := D.code.toArray
  let bs := D.inputs
  D.pc 0 == 5863 && D.pc (D.index 6566) == 6566 && decide (D.index 6566 < D.code.length) &&
    [false,true].all (fun extra => D.site (start g+extra.toNat)) &&
    (List.range D.code.length).all fun k =>
      (k ≥ D.index 6566 || D.pc k < 6566) &&
      (cs[k]?.any fun l =>
        decide (body[D.pc k]? = some l) &&
        (List.range' 256 128).all fun t =>
          Origin.edge (D.pc k) (D.pc (k+1)) k bs (test g t z) l)

theorem checked (hd : decodeKernelText text = .ok d) {g : Nat} (hg : g < 2) (z : Bool) :
    check d g z := by
  exact halves hd hg z check (by native_decide)

def trace (d : KDecoded) (b : Block w) := route d b.g (zero ℓ)

structure Path (f : Profile ℓ runs) (x : FA4.ThreadTape d runs u) (b : Block w) (n : Nat) : Prop where
  segment : Origin.Segment x n (trace d b).code
  holds : Holds (cut b) (seed u.2) (x.st n)
  pos : ∀ p, (trace d b).site p → n+(trace d b).index p < (runs u).length ∧
    f.pos u (n+(trace d b).index p) = b.tail p
  seen : ∀ p, 5863 < p → p < 6566 → f.reached u (b.tail p) →
    ∃ k < (trace d b).code.length, (trace d b).pc k = p

theorem path (A : Tail H b u R s) : ∃ n, Path f (tape u) b n := by
  let D := trace d b
  have ht := A.lane.group
  have ok := checked H.decode b.hg (zero ℓ)
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    List.getElem?_toArray,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨base,finish⟩,mid⟩,_⟩,lines⟩ := ok
  obtain ⟨left,right⟩ := listed b A.lane (f.wins u)
  obtain ⟨n,hn,first⟩ := H.listed A.lane.home left
  obtain ⟨m,hm,last⟩ := H.listed A.lane.home right
  have hb := start_state H A.lane hn first
  have firstpc : ((tape u).st n).pc = D.pc 0 := (H.pc hn first).trans base.symm
  have step : ∀ ⦃k l⦄, D.code[k]? = some l →
      d.body[D.pc k]? = some l ∧ Origin.edge (D.pc k) (D.pc (k+1)) k D.inputs
        (test b.g u.2 (zero ℓ)) l := by
    intro k l hk
    obtain ⟨l',eq,line,next⟩ := (lines k (List.getElem?_eq_some_iff.mp hk).1).2
    cases eq.symm.trans hk
    exact ⟨line,next _ (by simp; omega)⟩
  obtain ⟨seg,pc⟩ := Origin.follow (pc:=D.pc) (code:=D.code) (tape u) (H.active u A.lane.home)
    ⟨le_rfl,H.matrix.live u⟩ hn firstpc (fun _ _ hk => (step hk).1)
    (fun _ _ _ _ sub hk hp hs =>
      Origin.edge_next (cut:=fun _ => false) (sound A hb) (step hk).2 sub hk hp hs)
  change D.index 6566 < D.code.length at mid
  have le : n+D.index 6566 ≤ m := by
    have lt : n < m := by
      apply (f.lt hn hm).mp
      rw [first,last]
      exact .inr ⟨rfl,.inr ⟨rfl,by change 5863 < 6566; decide⟩⟩
    by_contra! gt
    have hpc := pc (m-n) (by omega)
    rw [Nat.add_sub_of_le lt.le,H.pc hm last] at hpc
    have less : m-n < D.index 6566 := by omega
    have row := (lines (m-n) (lt_trans less mid)).1
    change (decide (m-n ≥ D.index 6566) || decide (D.pc (m-n) < 6566)) = true at row
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at row
    change 6566 = D.pc (m-n) at hpc
    omega
  have atPc : ∀ k ≤ D.index 6566, f.pos u (n+k) = b.tail (D.pc k) := by
    intro k hk
    rw [Profile.between (x:=tape u) (fun hit => H.pc hit rfl) hm first last
      (Nat.le_add_right ..) (by omega : n+k ≤ m),pc k (by omega)]
    rfl
  have eq := atPc _ le_rfl
  change D.pc (D.index 6566) = 6566 at finish
  rw [finish] at eq
  obtain rfl := f.inj (lt_of_le_of_lt le hm) hm (eq.trans last.symm)
  refine ⟨n,seg,hb,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hp⟩ := of_decide_eq_true hp
    change D.index p < D.index 6566 at hi
    exact ⟨lt_trans (Nat.add_lt_add_left hi _) hm,(atPc _ hi.le).trans (congrArg b.tail hp)⟩
  · rintro p lo hi ⟨j,hj,pj⟩
    have ll : n < j := (f.lt hn hj).mp (by
      rw [first,pj]; exact .inr ⟨rfl,.inr ⟨rfl,lo⟩⟩)
    have rr : j < n+D.index 6566 := (f.lt hj hm).mp (by
      rw [pj,last]; exact .inr ⟨rfl,.inr ⟨rfl,hi⟩⟩)
    refine ⟨j-n,lt_trans (by omega) mid,?_⟩
    rw [← pc _ (by omega), Nat.add_sub_of_le ll.le, H.pc hj pj]
    rfl

def Route.word (D : Route) (g : Nat) (extra : Bool) : Origin :=
  .source (D.index (start g+extra.toNat)+1) (.reg (dst g+extra.toNat))

theorem Path.word (P : Path f (tape u) b n) (A : Tail H b u R s) (extra : Bool) :
    Origin.Refines (tape u) n ((trace d b).word b.g extra) {if extra then s.m else s.sum} := by
  have ok := checked H.decode b.hg (zero ℓ)
  simp only [check,Bool.and_eq_true] at ok
  have site := List.all_eq_true.mp ok.1.2 extra (by cases extra <;> simp)
  obtain ⟨hi,pi⟩ := P.pos _ site
  obtain ⟨j,hj,pj,word⟩ := A.words extra
  intro v hg
  rw [Route.word,Origin.gives_source,← Nat.add_assoc,f.inj hi hj (pi.trans pj.symm)] at hg
  exact Option.some.inj (hg.symm.trans word)

#print axioms path
end Lachesis.FA4Clc.Proof.Tail
