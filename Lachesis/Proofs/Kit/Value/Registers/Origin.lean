import Proofs.Kit.Flow.Return

/-!
# Register origins along a path

Each source is an expression over register snapshots and actual read records.
Its interpretation is relational. A use of an unspecified result carries the
model's `gives` or `Holds`, including all choices at NaNs. Expressions can stop
at any shared intermediate, naming the actual register at that point, so two
uses of the same approximate result can keep the very same word.
-/

namespace Lachesis.Flow

inductive Origin
  | source (atStep : Nat) (a : Src Nat)
  | tensor (atStep j : Nat)
  | alu (o : AluOp) (args : List Origin)
  | approx (g : Float.Fn) (ftz : Bool) (args : List Origin)
  | part (x : Origin) (lo w : Nat)
  deriving Repr

namespace Origin

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}

inductive Gives (x : Tape e rs) (base : Nat) : Origin → Nat → Prop
  | source {i a n} (h : (x.st (base+i)).val e a = some n) : Gives x base (.source i a) n
  | tensor {i j r ls v n} (h : rs[base+i]? = some r)
      (u : r.unit[0]?.bind (·[j]?) = some ⟨ls,.read .weak (.feed .tmem) v⟩)
      (hv : Loaded 4 v n) : Gives x base (.tensor i j) n
  | alu {o : AluOp} {args ns n} (h : List.Forall₂ (Gives x base) args ns) (hv : o.gives ns n) :
      Gives x base (.alu o args) n
  | approx {g ftz args ns n} (h : List.Forall₂ (Gives x base) args ns) (hv : Float.Holds g ftz ns n) :
      Gives x base (.approx g ftz args) n
  | part {a n} (lo w) (h : Gives x base a n) : Gives x base (.part a lo w) (bits n lo w)

mutual
  private def same : Origin → Origin → Bool
    | .source i d, .source j u => i == j && d == u
    | .tensor i k, .tensor j l => i == j && k == l
    | .alu o xs, .alu p ys => o == p && sameList xs ys
    | .approx g f xs, .approx h t ys => g == h && f == t && sameList xs ys
    | .part x i w, .part y j v => same x y && i == j && w == v
    | _, _ => false
  private def sameList : List Origin → List Origin → Bool
    | [], [] => true
    | x :: xs, y :: ys => same x y && sameList xs ys
    | _, _ => false
end

private theorem same_iff (a : Origin) : ∀ b, same a b ↔ a = b := by
  induction a using Origin.rec (motive_2 := fun xs => ∀ ys, sameList xs ys ↔ xs = ys)
  case nil ys => cases ys <;> simp [sameList]
  case cons h t ih it ys => cases ys <;> simp [sameList,ih,it]
  all_goals intro b; cases b <;> simp_all [same,and_assoc]

instance : DecidableEq Origin := fun a b => decidable_of_iff (same a b = true) (same_iff a b)

variable {x : Tape e rs} {base i j k n : Nat} {a : Src Nat} {o : AluOp} {xs : List Origin}

@[simp] theorem gives_source :
    Gives x base (.source i a) n ↔ (x.st (base+i)).val e a = some n := by
  constructor
  · intro h; cases h; assumption
  · exact Gives.source

theorem gives_alu : Gives x base (.alu o xs) n ↔
    ∃ ns, List.Forall₂ (Gives x base) xs ns ∧ o.gives ns n := by
  constructor
  · intro h; cases h with | alu h h' => exact ⟨_,h,h'⟩
  · rintro ⟨_,h,h'⟩; exact .alu h h'

theorem gives_approx {g : Float.Fn} {ftz : Bool} : Gives x base (.approx g ftz xs) n ↔
    ∃ ns, List.Forall₂ (Gives x base) xs ns ∧ Float.Holds g ftz ns n := by
  constructor
  · intro h; cases h with | approx h h' => exact ⟨_,h,h'⟩
  · rintro ⟨_,h,h'⟩; exact .approx h h'

theorem gives_part {y : Origin} : Gives x base (.part y i j) n ↔
    ∃ m, Gives x base y m ∧ n = bits m i j := by
  constructor
  · intro h; cases h with | part _ _ h => exact ⟨_,h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact .part _ _ h

theorem Gives.tensor_eq {w : Nat} (h : Gives x base (.tensor i j) n)
    (hv : ∀ r, rs[base+i]? = some r → ∃ ls v,
      r.unit[0]?.bind (·[j]?) = some ⟨ls,.read .weak (.feed .tmem) v⟩ ∧ v.part 32 0 = some w) :
    n = w ∧ n < 2^32 := by
  cases h with
  | tensor hr he hl =>
    obtain ⟨_,v,he',hv⟩ := hv _ hr
    cases he'.symm.trans he
    rename_i v
    cases v <;> try contradiction
    simp only [Val.part,bits,Nat.mul_zero,pow_zero,Nat.div_one,Option.some.injEq] at hv
    exact ⟨Eq.trans hl hv,hl.symm ▸ Nat.mod_lt _ (by decide)⟩

theorem Gives.unary {p : Origin} (h : Gives x base (.alu o [p]) n) :
    ∃ u, Gives x base p u ∧ o.gives [u] n := by
  match gives_alu.mp h with
  | ⟨_,.cons hu .nil,ho⟩ => exact ⟨_,hu,ho⟩

theorem Gives.binary {p q : Origin} (h : Gives x base (.alu o [p,q]) n) :
    ∃ u v, Gives x base p u ∧ Gives x base q v ∧ o.gives [u,v] n := by
  match gives_alu.mp h with
  | ⟨_,.cons hu (.cons hv .nil),ho⟩ => exact ⟨_,_,hu,hv,ho⟩

theorem Gives.ternary {p q r : Origin} (h : Gives x base (.alu o [p,q,r]) n) :
    ∃ u v w, Gives x base p u ∧ Gives x base q v ∧ Gives x base r w ∧ o.gives [u,v,w] n := by
  match gives_alu.mp h with
  | ⟨_,.cons hu (.cons hv (.cons hw .nil)),ho⟩ => exact ⟨_,_,_,hu,hv,hw,ho⟩

theorem determined {ns : List Nat} (hd : detOp o) (h : o.gives ns n) : n = o.apply ns := by
  rwa [AluOp.gives,detOp_unspec hd,beq_iff_eq] at h

theorem Gives.pack {p q : Origin} {w : Nat} (h : Gives x base (.alu (.pack w) [p,q]) n) :
    ∃ u v, Gives x base p u ∧ Gives x base q v ∧ n = cat w v u := by
  obtain ⟨u,v,hu,hv,ho⟩ := h.binary
  exact ⟨u,v,hu,hv,determined rfl ho⟩

theorem Gives.imm (h : Gives x base (.source i (.imm j)) n) : n = j :=
  (Option.some.inj (gives_source.mp h)).symm

abbrev Table := Std.HashMap Nat Origin

def read (b : Table) (i : Nat) : Src Nat → Origin
  | .reg d => b[d]?.getD (.source 0 (.reg d))
  | .imm n => .source 0 (.imm n)
  | a => .source i a

/-- Soundness only has to speak about registers that really contain a word.
The run itself supplies initialized operands for instructions it takes. -/
def Tracked (x : Tape e rs) (base : Nat) (b : Table) (s : State) : Prop :=
  ∀ ⦃d n⦄, s.regs d = some n → Gives x base (read b 0 (.reg d)) n

variable {b : Table} {s : State} {v : Origin} {d : Nat}

theorem Tracked.set (h : Tracked x base b s) (d : Nat) (hv : Gives x base v n) :
    Tracked x base (b.insert d v) (s.set d n) := by
  intro r y hr
  simp only [Warp.set_regs] at hr
  simp only [read, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases hd : r = d
  · subst r; simpa [← Option.some.inj (by simpa using hr : some n = some y)] using hv
  rw [ite_eq_right (Ne.symm hd)]
  exact h (d := r) (by simpa [hd] using hr)

theorem Tracked.reads (h : Tracked x base b (x.st (base+i))) {as : List (Src Nat)} {ns : List Nat}
    (he : as.mapM ((x.st (base+i)).val e) = some ns) :
    List.Forall₂ (Gives x base) (as.map (read b i)) ns := by
  induction as generalizing ns with
  | nil => cases he; exact .nil
  | cons a as ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨n,hn,_,hs,rfl⟩ := he
    refine .cons ?_ (ih hs)
    cases a with
    | reg d => exact h (d := d) hn
    | imm _ => exact .source hn
    | _ => exact .source hn

end Origin

end Lachesis.Flow
