import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Matrix.Port
import Proofs.Kit.Matrix.Unit
import Proofs.Kit.Step

/-! # Reading the actual arguments, operands and cells of a matrix step -/

namespace Lachesis

theorem Front.rectangle_at {c a m n row col : Nat} (hr : row < m) (hc : col < n) :
    (rectangle c a m n)[n*row+col]? = some (.cell c row (a+col)) := by
  rw [rectangle,List.flatMap_def,flatten_getElem? (n := n) (fun _ h => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp) hc]
  simp only [List.getElem?_map,List.getElem?_range hr,List.getElem?_range hc,Option.map_some,Option.bind_some]

theorem Prog.Executes.unit_read {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta]
    [DecidableEq Clu] [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
    {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
    {t : Th} {n u j : Nat} {r : StepOut L} {x : Ev L} {fp : List L} {s : Strength Rd}
    {o : Use .unit} {v : Val} (h : P.Executes runs G)
    (hr : (runs t)[n]? = some r) (hb : (r.unit[u]?).bind (·[j]?) = some ⟨fp,.read s o v⟩)
    (hi : ownAt runs t n 0 u = some x) :
    ∃ e q, G.ev e = .unit q ⟨fp,.read s o v⟩ ∧ G.ev q = .own t (t,n) 0 x := by
  obtain ⟨e,q,a,he,hq,_,ha⟩ := h.unit_event hr hb hi
  rw [Access.mapR_read ha] at he
  exact ⟨_,_,he,hq⟩

namespace Flow

/-- The `mmaOf` in a checked multiply step equals the one evaluated on
the port's argument values. Preserve the step itself for `Mma.cell`. -/
theorem Seen.mma {L : Type} {e : Env Nat L} {v v' : State} {r : StepOut L}
    {o d a b q en : Nat} {aT : Option Nat}
    (hs : Seen e v (some ⟨.mma o aT,[d,a,b,q,en]⟩))
    (hf : v.fault = false) (hv : Valid e v r v') :
    ∃ u x y z h cs,
      e.mmaOf v .f16 u o x aT y z [] none h =
        e.mmaOf v .f16 (.imm d) o (.imm a) aT (.imm b) (.imm q) [] none (.imm en) ∧
      Instr.step e v (.mma .f16 u o x aT y z [] none h) cs = some (r,v') := by
  obtain ⟨i,ds,⟨g,hg,hb⟩,hm⟩ := hs
  obtain ⟨u,x,y,z,h,rfl,ha⟩ := hm.matrix
  obtain ⟨cs,hc⟩ := took hg hb hf hv
  refine ⟨u,x,y,z,h,cs,?_,hc⟩
  simp only [mapM_head] at ha
  obtain ⟨hu,hx,hy,hz,hh,-⟩ := ha
  simp only [Env.mmaOf,hu,hx,hy,hz,hh]
  rfl

end Flow

#print axioms Front.rectangle_at
#print axioms Prog.Executes.unit_read
#print axioms Flow.Seen.mma

end Lachesis
