import Proofs.FA4.Output.Cell
import Proofs.FA4.Matrix.Timeline
import Proofs.FA4.Protocol.Emission
import Proofs.Kit.Value.Transfer
import Proofs.Kit.Value.Writer

/-!
# A cell's users on a stream of blocks

The schedule supplies the three classes of operations in the safety
proof, their actual instruction points, and the synchronization edges
between the matrix warp and the lanes. Instruction order, same-unit
dependency, uniqueness of a writer and the last-writer tests are common.
-/

namespace Lachesis.FA4

open Out

open Front Lachesis.FA4.Matrix Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {a : StepOut Loc} {i w q x r : E} {p p' : Point} {l : Loc}
  {c j k row col : Nat} {o : Bool} {op op' : LaneOp} {b b' : B}

/-- Stage zero names one issuing event. For a fixed cell there is at
most one write in the recorded unit, even for a multi-register store. -/
def Single (a : StepOut Loc) (l : Loc) : Prop :=
  (∃ y, a.own[0]? = some [y]) ∧
  ∀ (u j k : Nat) (v w : Access Loc Nat .unit), (a.unit[u]?).bind (·[j]?) = some v →
    (a.unit[u]?).bind (·[k]?) = some w → l ∈ v.fp → l ∈ w.fp →
    v.op.writes → w.op.writes → ¬v.op.reads → ¬w.op.reads → j = k

theorem Single.mma {m : Mma} {src : List (List Loc × AsyncOperand)} {dst : List Loc}
    (h : m.Record src dst a) : Single a l := by
  refine ⟨by rw [h.1]; exact ⟨_,rfl⟩,?_⟩
  intro _ _ _ _ _ ha hb _ _ hw hx _ _
  exact (h.write_index ha hw).trans (h.write_index hb hx).symm

theorem Single.lane {base n home r : Nat} {wr : Bool} {y : Ev Loc} {us : List (Access Loc Nat .unit)}
    (ho : a.own[0]? = some [y]) (hu : a.unit = [us]) (len : us.length = n)
    (cells : ∀ j < n,
      let l : Loc := .cell home r (base+j)
      if wr then ∃ v, us[j]? = some ⟨[l],.write .weak v⟩
      else ∃ v, us[j]? = some ⟨[l],.read .weak (.feed .tmem) v⟩) :
    Single a (.cell c row col) := by
  refine ⟨⟨_,ho⟩,?_⟩
  have pos {u j : Nat} {v : Access Loc Nat .unit}
      (h : (a.unit[u]?).bind (·[j]?) = some v) (mem : Loc.cell c row col ∈ v.fp) :
      col = base+j := by
    rw [hu] at h
    cases u with
    | succ => simp at h
    | zero =>
      change us[j]? = some v at h
      have cell := cells j (len ▸ (List.getElem?_eq_some_iff.mp h).1)
      dsimp only at cell
      split at cell <;> obtain ⟨_,he⟩ := cell <;> rw [h] at he <;> cases he <;>
        exact (Loc.cell.inj (List.mem_singleton.mp mem)).2.2
  intro _ _ _ _ _ ha hb h₁ h₂ _ _ _ _
  exact Nat.add_left_cancel ((pos ha h₁).symm.trans (pos hb h₂))

namespace Timeline

variable {D : Timeline ℓ B E}

def occupants (D : Timeline ℓ B E) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (c row col : Nat) (o : Bool) (g : Nat) : Out.Cell E where
  product z j x := ∃ b t p i, D.phase b = z ∧ D.group b = g ∧
    D.touch t p i x ∧ D.acc t i x b o j ∧ G.In x (.cell c row col)
  lane z x := ∃ b t p i j, ∃ op : LaneOp, D.phase b = z ∧ D.group b = g ∧ op.output = o ∧
    D.touch t p i x ∧ D.move t i x b j op row col ∧ G.In x (.cell c row col)
  feed z x := ∃ b t p i j, D.phase b = z ∧ D.group b = g ∧ o = false ∧
    D.touch t p i x ∧ D.feed t i x b j col

/-- On a given half of the tile, earlier phases precede the store.
Within one phase a read of the same cell can only be a score read
before a pack, or the matching 16-column rescale read. A drain and
a rescale cannot both be valid. Each kernel supplies its loop indices,
block count and the two inequalities on program counters. -/
theorem Handoffs.lane_order (H : D.Handoffs c d f G) (tile key count : B → Nat)
    (earlier : ∀ {b b'}, D.phase b < D.phase b' →
      tile b < tile b' ∨ tile b = tile b' ∧ key b < key b')
    (inject : ∀ {b b'}, D.group b = D.group b' → D.phase b = D.phase b' → b = b')
    (site : ∀ b op j, (D.lane b op j).outer = tile b+1 ∧ (D.lane b op j).inner = key b+op.output.toNat)
    (valid : ∀ {t i e b j op row col}, D.move t i e b j op row col →
      Lane.valid ⟨op,D.group b,j⟩ (count b) t.2 (key b))
    (pack : ∀ b j k, j < 4 → (D.lane b .score j).pc < (D.lane b .pack k).pc)
    (correct : ∀ b j, (D.lane b .rescaleLd j).pc < (D.lane b .rescaleSt j).pc)
    {t u i q w x b b' j k op op' row col}
    (a : D.move t i w b j op row col) (m : D.move u q x b' k op' row col)
    (ho : op.output = op'.output) (hg : D.group b = D.group b') (hw : op'.write)
    (hp : D.phase b ≤ D.phase b') (hs : op.write → D.phase b < D.phase b') :
    D.lane b op j < D.lane b' op' k := by
  change Point.Lt _ _
  rw [Point.Lt,(site b op j).1,(site b' op' k).1,(site b op j).2,(site b' op' k).2,ho]
  rcases hp.lt_or_eq with h|h
  · have := earlier h
    omega
  obtain rfl := inject hg h
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  have no : op.write = false := Bool.eq_false_iff.mpr fun e => (lt_irrefl _) (hs e)
  have ha := valid a
  have hb := valid m
  have hc := (H.transfer a).2.2.2.2.2
  have hd := (H.transfer m).2.2.2.2.2
  cases op <;> cases op' <;> simp [LaneOp.output,LaneOp.write] at ho no hw
  · exact pack b j k ha.2.2.2
  · simp [Lane.col,Lane.n] at hc hd
    rw [show k = j by omega]
    exact correct b j
  · simp [Lane.valid] at ha hb
    omega

/-- Uniqueness and order within each phase, together with the times
the allocator grants and frees tensor memory, strengthen conflict order
to a statement about which word every read must return. -/
structure Facts (D : Timeline ℓ B E) (c : Nat) (d : KDecoded) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop extends D.Handoffs c d f G where
  admitted : G.Admitted
  groups : ∀ b, D.group b < 2
  inject : ∀ {b b'}, D.group b = D.group b' → D.phase b = D.phase b' → b = b'
  oneProduct : ∀ {t i e b o j n a l}, D.acc t i e b o j →
    (runs t)[n]? = some a → f.pos t n = D.mul b o j → Single a l
  oneLane : ∀ {t i e b j op row col n a}, D.move t i e b j op row col →
    (runs t)[n]? = some a → f.pos t n = D.lane b op j → Single a (.cell c row col)
  mul_lt : ∀ {b b' o j k}, (D.phase b < D.phase b' ∨ b = b' ∧ j < k) →
    D.mul b o j < D.mul b' o k
  lane_lt : ∀ {t u i q w x b b' j k op op' row col},
    D.move t i w b j op row col → D.move u q x b' k op' row col →
    op.output = op'.output → D.group b = D.group b' → op'.write →
    D.phase b ≤ D.phase b' → (op.write → D.phase b < D.phase b') → D.lane b op j < D.lane b' op' k
  bounds : ∀ {t p i w u p' q r x row col}, D.touch t p i w → D.touch u p' q r →
    G.In w (.cell c row col) → G.In r (.cell c row col) → ¬G.IsInit x →
    G.In x (.cell c row col) → G.Cause x w ∨ G.Cause r x ∨ ∃ t p i, D.touch t p i x

end Timeline
end Lachesis.FA4
