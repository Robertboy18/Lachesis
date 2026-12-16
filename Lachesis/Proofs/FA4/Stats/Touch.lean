import Proofs.FA4.Stats.Trace
import Proofs.FA4.Matrix.Execution
import Proofs.Kit.Matrix.Data

/-! # Scalar accesses and their exact bytes -/

namespace Lachesis.FA4.Stats

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p : Point} {r : StepOut Loc} {b b' : Cell ℓ}
  {wr wr' : Bool} {e x : E} {l : Loc} {n m k : Nat}

/-- The exchange indexed by a tile and a round. The scheduler determines
which CTAs execute that round and its instruction points. The producer,
consumer and shared address depend solely on row and statistic. -/
structure Exchange (ℓ : KLaunch) (B : Type) where
  active : B → Fin ℓ.nctas → Prop
  point : B → Bool → Point
  phase : B → Nat
  row : B → Nat
  extra : B → Bool
  bound : ∀ b, row b < 256

namespace Exchange

variable {B : Type} (D : Exchange ℓ B) {b b' : B}

def request (b : B) (wr : Bool) : Request := ⟨wr,D.row b,D.extra b⟩

def addr (b : B) := (D.request b true).addr

def Uses (b : B) (t : Thread ℓ) (wr : Bool) :=
  D.active b t.1 ∧ t.2.val = (D.request b wr).lane

structure Hit (D : Exchange ℓ B) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (b : B) (wr : Bool) (e : E) : Prop where
  uses : D.Uses b t wr
  point : At f G t (D.point b wr) 0 e
  event : ∃ j, if wr then ∃ u, G.ev e = .own t (t,j) 0 (.acc ⟨four t.1 (D.addr b),.write .weak u⟩)
      else ∃ u, G.ev e = .own t (t,j) 0 (.acc ⟨four t.1 (D.addr b),.read .weak .ret u⟩)

def Touch (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) : Prop :=
  ∃ t b wr, D.Hit f G t b wr e

variable {D}

theorem Hit.writes (h : D.Hit f G t b wr e) :
    G.Writes e ↔ wr = true := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.Writes,Exec.acc?,he,Op.writes]

theorem Hit.read (h : D.Hit f G t b wr e) : G.Reads e ↔ wr = false := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.Reads,Exec.acc?,he,Op.reads]

theorem Hit.byte (h : D.Hit f G t b wr e) :
    G.In e l ↔ ∃ j < 4, l = shared t.1 (D.addr b+j) := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.In,Exec.fp,he,Ev.fp,four,eq_comm]

theorem Hit.overlap (h : D.Hit f G t b wr e) (h' : D.Hit f G t' b' wr' x)
    (hl : G.In e l) (hl' : G.In x l) :
    t.1 = t'.1 ∧ D.row b = D.row b' ∧ D.extra b = D.extra b' := by
  obtain ⟨j,hj,he⟩ := h.byte.mp hl
  obtain ⟨j',hj',he'⟩ := h'.byte.mp hl'
  have hm := he.symm.trans he'
  simp only [shared,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at hm
  refine ⟨Fin.ext hm.2.1.1,?_⟩
  have := D.bound b
  have := D.bound b'
  simp only [addr,request,Request.addr] at hm
  cases h₀ : D.extra b <;> cases h₁ : D.extra b' <;> simp [h₀,h₁] at hm ⊢ <;> omega

theorem Touch.writes_num (h : D.Touch f G e) (hw : G.Writes e) : ∃ n, G.wv e = .num n := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain rfl := h.writes.mp hw
  obtain ⟨_,u,he⟩ := h.event
  exact ⟨u,by simp [Exec.wv,Exec.acc?,he]⟩

theorem Touch.data (h : D.Touch f G e) : G.Data e := by
  obtain ⟨t,b,wr,h⟩ := h
  cases wr <;> obtain ⟨_,_,he⟩ := h.event
  · exact .read he
  · exact .write he

theorem Touch.origin (ev : (ℓ.prog d).Executes runs G) (h : D.Touch f G e) (hl : G.In e l) :
    G.originCta e = G.home l := by
  have ⟨_,_,_,_,_,_,_,_,hh,_⟩ := ev
  obtain ⟨t,b,wr,h⟩ := h
  obtain ⟨_,_,rfl⟩ := h.byte.mp hl
  obtain ⟨_,_,_,_,he⟩ := h.point
  simp only [Exec.originCta,he,hh]
  exact ev.own_cta he

end Exchange

def cells (ℓ : KLaunch) : Exchange ℓ (Cell ℓ) :=
  ⟨fun b c => b.i < passes ℓ c,Cell.point,Cell.phase,Cell.row,Cell.extra,Cell.bound⟩

theorem Records.units (h : Records ℓ t p r) : r.unit = [] := by
  obtain ⟨b,wr,_,_,h⟩ := h
  cases wr <;> obtain ⟨_,rfl⟩ := h <;> rfl

theorem Records.protocol (h : Records ℓ t p r) : FA4.Records t.1 none r := by
  obtain ⟨b,wr,_,_,h⟩ := h
  have hoff : ∀ l ∈ four t.1 b.addr, OffWord l := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    change 240 ≤ b.addr+j
    have := b.bounds
    omega
  cases wr <;> obtain ⟨_,rfl⟩ := h
  all_goals
    refine ⟨?_,by simp⟩
    intro s hs e he
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := List.mem_singleton.mp he
    exact ⟨hoff,trivial⟩

theorem Records.touch_own {y : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,n) k (.acc y)) (hr : (runs t)[n]? = some r)
    (hb : (r.own[k]?).bind (·[m]?) = some (.acc y)) (hm : Records ℓ t (f.pos t n) r) :
    (cells ℓ).Touch f G e := by
  obtain ⟨b,wr,hu,hp,hm⟩ := hm
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  cases wr <;> obtain ⟨u,rfl⟩ := hm <;> cases k <;> cases m <;> simp at hb
  all_goals subst y
  · exact ⟨t,b,false,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩
  · exact ⟨t,b,true,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩

theorem range (h : (cells ℓ).Touch f G e) (hl : G.In e l) :
    ∃ c n, 284 ≤ n ∧ n < 2332 ∧ l = shared c n := by
  obtain ⟨t,b,_,h⟩ := h
  obtain ⟨j,hj,he⟩ := h.byte.mp hl
  change l = shared t.1 (b.addr+j) at he
  have := b.bounds
  exact ⟨_,_,by omega,by omega,he⟩

end Lachesis.FA4.Stats
