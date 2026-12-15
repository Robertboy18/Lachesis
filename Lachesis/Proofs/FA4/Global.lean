import Proofs.FA4.SumStore
import Proofs.FA4.Staging.Data

/-!
# Ownership of global bytes

An O byte fixes the work item and tensor box. An LSE byte fixes the work
item and row. The row gives both the half and the correction lane, and the
work item gives both the CTA and the pass. This recovers a single event in
either case even when input and output allocations coincide.
-/

namespace Lachesis.FA4.Global

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)
open Protocol (At)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}

section

variable (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)

def Row (e : E) : Prop :=
  ∃ t : Thread ℓ, ∃ n i k ls v,
    t.2.val/128 = 2 ∧ f.pos t n = ⟨i+1,keys ℓ,4772+8*k⟩ ∧
    (runs t)[n]? = some ⟨[[.acc ⟨ls,.write .weak v⟩]],[]⟩ ∧
    G.ev e = .own t (t,n) 0 (.acc ⟨ls,.write .weak v⟩) ∧
    ∀ l, G.In e l → ∃ m, Output.Writes ℓ d (.lse (work ℓ t.1 i) (128*k+t.2.val%128)) m ∧
                          ℓ.allocLoc 1 m = some l

inductive Touch (e : E) : Prop where
  | input (h : Staging.Input d G e)
  | shipped (h : Staging.Shipped d f G e)
  | row (h : Row d f G e)

end

variable {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e x : E} {l : Loc}

theorem Touch.lse {t : Thread ℓ} {i k j : Nat} {r : StepOut Loc} {a : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,i) k (.acc a)) (hr : (runs t)[i]? = some r)
    (hb : (r.own[k]?).bind (·[j]?) = some (.acc a))
    (hm : SumStore ℓ d t (f.pos t i) r) : Touch d f G e := by
  obtain ⟨z,g,ht,hp,ls,v,rfl,hls⟩ := hm
  obtain ⟨rfl,rfl,hx⟩ := (StepOut.own_one ..).mp hb
  obtain rfl := Ev.acc.inj hx
  exact .row ⟨t,i,z,g,ls,v,ht,hp,hr,he,by simpa [Exec.In,Exec.fp,Ev.fp,he] using hls⟩

private theorem Row.output (h : Row d f G e) (hl : G.In e l) :
    ∃ i y m, Output.Writes ℓ d (.lse i y) m ∧ ℓ.allocLoc 1 m = some l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := h
  exact ⟨_,_,hs l hl⟩

theorem Touch.heap (h : Touch d f G e) (hl : G.In e l) : ∃ k b, l = .heap k b := by
  cases h with
  | input h => exact h.heap hl
  | shipped h => exact h.heap hl
  | row h =>
    obtain ⟨_,_,_,_,ha⟩ := h.output hl
    exact allocLoc_heap ha

theorem Touch.data (h : Touch d f G e) : G.Data e := by
  cases h with
  | input h => exact h.data
  | shipped h => exact h.data
  | row h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := h
    exact .write he

theorem Touch.writes_num (h : Touch d f G e) (hw : G.Writes e)
    (hv : ∀ r, Staging.Touch d f G r → G.Reads r → ∃ n, G.rv r = .num n) :
    ∃ n, G.wv e = .num n := by
  cases h with
  | input h => exact (h.no_write hw).elim
  | shipped h => exact h.writes_num hv
  | row h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := h
    simp [Exec.wv,Exec.acc?,he]

theorem Touch.read_input (h : Touch d f G e) (hr : G.Reads e) : Staging.Input d G e := by
  cases h with
  | input h => exact h
  | shipped h => exact (h.write.2 hr).elim
  | row h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := h
    simp [Exec.Reads,Exec.acc?,he,Op.reads] at hr

private theorem Row.unique (H : Execution d f G) (hc : Contract ℓ d) (h : Row d f G e) (h' : Row d f G x)
    (hl : G.In e l) (hl' : G.In x l) : e = x := by
  obtain ⟨t,n,i,k,ls,v,ht,hp,hr,he,hs⟩ := h
  obtain ⟨t',n',i',k',ls',v',ht',hp',hr',he',hs'⟩ := h'
  obtain ⟨m,hw,ha⟩ := hs _ hl
  obtain ⟨m',hw',ha'⟩ := hs' _ hl'
  obtain rfl := allocLoc_inj ha ha'
  obtain ⟨hwk,hrow⟩ := Output.lse.inj (hc.output_inj hw hw')
  obtain ⟨hcta,rfl⟩ := work_inj (by rw [← hc.grid_size]; exact t.1.isLt)
    (by rw [← hc.grid_size]; exact t'.1.isLt) hwk
  obtain rfl : k = k' := by omega
  obtain rfl : t = t' := Prod.ext (Fin.ext hcta) (Fin.ext (by omega))
  have atE : At f G t ⟨i+1,keys ℓ,4772+8*k⟩ 0 e := ⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,he⟩
  have atX : At f G t ⟨i+1,keys ℓ,4772+8*k⟩ 0 x := ⟨n',_,(List.getElem?_eq_some_iff.mp hr').1,hp',he'⟩
  exact atE.same_event atX H.events.upTo hr hp rfl

private theorem Row.not_shipped (hc : Contract ℓ d) (h : Row d f G e) (h' : Staging.Shipped d f G x)
    (hl : G.In e l) (hl' : G.In x l) : False := by
  obtain ⟨_,_,_,hw,ha⟩ := h.output hl
  obtain ⟨_,_,_,_,hw',ha'⟩ := h'.output hl'
  obtain rfl := allocLoc_inj ha ha'
  cases hc.output_inj hw hw'

theorem Touch.no_race (H : Execution d f G) (T : Staging.Trace d f) (hc : Contract ℓ d)
    (h : Touch d f G e) (h' : Touch d f G x) (hl : G.In e l) (hl' : G.In x l)
    (hw : G.Writes e) : e = x := by
  cases h with
  | input h => exact (h.no_write hw).elim
  | shipped h =>
    cases h' with
    | input h' => exact (h'.disjoint hc h hl' hl).elim
    | shipped h' => exact h.unique H T hc h' hl hl'
    | row h' => exact (h'.not_shipped hc h hl' hl).elim
  | row h =>
    cases h' with
    | input h' =>
      obtain ⟨idx,hi,m,hm,n,hn,h₀⟩ := h'.reach _ hl'
      obtain ⟨_,_,_,ho,h₁⟩ := h.output hl
      obtain rfl := allocLoc_inj h₀ h₁
      exact (hc.output_avoids ho hi hm hn).elim
    | shipped h' => exact (h.not_shipped hc h' hl hl').elim
    | row h' => exact h.unique H hc h' hl hl'

end Lachesis.FA4.Global
