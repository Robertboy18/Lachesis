import Proofs.FA4.Stats.Inspect
import Proofs.FA4.Scalar

/-!
# The two scalar records in one exchange

The round index is one-based within a tile. The first key block
establishes the scale and has no exchange. The suffix after the last
block uses the same protocol and has a second word per row.
-/

namespace Lachesis.FA4.Stats

open Lachesis.Front
open Cut (Slice Frame)

structure Cell (ℓ : KLaunch) where
  i : Nat
  j : Nat
  row : Nat
  extra : Bool
  pos : 0 < j
  end_le : j ≤ keys ℓ
  tail : extra → j = keys ℓ
  bound : row < 256

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {s : Slice} {w wr : Bool} {b : Cell ℓ} {q : Request}
  {n k u : Nat}

namespace Cell

def request (b : Cell ℓ) (wr : Bool) : Request := ⟨wr,b.row,b.extra⟩

def point (b : Cell ℓ) (wr : Bool) : Point :=
  ⟨b.i+1,b.j,(b.request wr).pc (b.j == keys ℓ)⟩

def phase (b : Cell ℓ) := b.i*(keys ℓ+1)+b.j

def Uses (b : Cell ℓ) (t : Thread ℓ) (wr : Bool) : Prop :=
  b.i < passes ℓ t.1 ∧ t.2.val = (b.request wr).lane

def addr (b : Cell ℓ) := (b.request true).addr

theorem bounds (b : Cell ℓ) : b.addr % 4 = 0 ∧ 284 ≤ b.addr ∧ b.addr+4 ≤ 2332 := by
  have hb := b.bound
  unfold addr request Request.addr
  cases b.extra <;> simp <;> omega

end Cell

def Request.record (c : Nat) (r : StepOut Loc) (q : Request) : Prop :=
  if q.write then ∃ u, r = ⟨[[.acc ⟨four c q.addr,.write .weak u⟩]], []⟩
  else ∃ u, r = ⟨[[.acc ⟨four c q.addr,.read .weak .ret u⟩]], []⟩

def Records (ℓ : KLaunch) (t : Thread ℓ) (p : Point) (r : StepOut Loc) : Prop :=
  ∃ b : Cell ℓ, ∃ wr, b.Uses t wr ∧ p = b.point wr ∧ (b.request wr).record t.1 r

structure Trace (d : KDecoded) (f : Profile ℓ runs) : Prop where
  prior : ∀ {t b wr}, Cell.Uses (ℓ := ℓ) b t wr → f.Prior d t (b.point wr)
  record : ∀ {t b wr n r}, (runs t)[n]? = some r → Cell.Uses (ℓ := ℓ) b t wr →
    f.pos t n = b.point wr → (b.request wr).record t.1 r

private theorem mem_rows : q ∈ rows u w ↔
    q.row < 256 ∧ u = q.lane ∧ q.extra = w := by
  rcases q with ⟨(_|_),r,z⟩ <;> simp [rows,Request.lane] <;> split_ifs <;> simp
  all_goals by_cases hx : z = w <;> simp [hx]; omega

private theorem mem_requests (hs : s.Valid n k u) (hk : 0 < k) :
    q ∈ requests (s.frame n k u w) ↔
    0 < s.o ∧ s.o ≤ n ∧ 0 < s.j ∧ q.row < 256 ∧ u = q.lane ∧ (q.extra → s.j = k) := by
  have := hs.2.1
  simp only [requests,Slice.frame,Slice.stage]
  cases he : q.extra <;> split_ifs <;> simp [mem_rows,he] <;> omega

theorem Cell.Uses.slice (hu : b.Uses t wr) : Slice.Valid (passes ℓ t.1) (keys ℓ) t.2 ⟨b.i+1,b.j⟩ := by
  have hlt : t.2.val < 416 := by
    rw [hu.2]
    simp only [request,Request.lane]
    have := b.bound
    cases wr <;> simp <;> omega
  exact ⟨by have := hu.1; dsimp; omega,b.end_le,fun _ _ => by omega,
    fun _ => ⟨Nat.succ_pos _,hu.1,by simp [Cut.multi,hlt]⟩⟩

theorem Cell.Uses.at_frame (hu : b.Uses t wr) (w : Bool) :
    let a := Slice.frame (passes ℓ t.1) (keys ℓ) t.2 w ⟨b.i+1,b.j⟩
    b.request wr ∈ requests a ∧ (a.stage == .tail) = (b.j == keys ℓ) := by
  refine ⟨(mem_requests hu.slice (keys_range ℓ).1).mpr
    ⟨Nat.succ_pos _,hu.1,b.pos,b.bound,hu.2,b.tail⟩,?_⟩
  simp [Slice.frame,Slice.stage,show ¬passes ℓ t.1 < b.i+1 from Nat.not_lt.mpr hu.1,b.pos.ne']

theorem of_frame (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hm : q ∈ requests (s.frame (passes ℓ t.1) (keys ℓ) t.2 w)) :
    ∃ b : Cell ℓ, ∃ wr, b.Uses t wr ∧ q = b.request wr ∧ s = ⟨b.i+1,b.j⟩ := by
  obtain ⟨ho,ho',hj,hb,ht,he⟩ := (mem_requests hs (keys_range ℓ).1).mp hm
  exact ⟨⟨s.o-1,s.j,q.row,q.extra,hj,hs.2.1,he,hb⟩,q.write,⟨by dsimp; omega,ht⟩,rfl,
    by dsimp; rw [Nat.sub_add_cancel ho]⟩

end Lachesis.FA4.Stats
