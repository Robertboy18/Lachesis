import Proofs.Kit.Staging.Copy
import Proofs.FA4Clc.Write.Issued
import Proofs.FA4Clc.Output.Touch

/-!
# Reading the output events by their instruction sites

An access in a vector record names one of its four components.
The tensor store gives a shared source read and a global
copy. Both are attached to the same visit.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread shared)
open FA4.Protocol (At)
open FA4.Staging (word oBase vectorBase)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {n k : Nat} {l : Loc} {e j : E}
  {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Mailbox.Stream}

theorem Drain.of_record {i g q n : Nat} {src : List Loc} {val : Val}
    {ps : List (Option Nat × Nat)}
    (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (warp : t.2.val/32 = 13)
    (hg : g < 2) (hq : q < 2) (point : At f G t (tail w i (storePC g q)) 0 j)
    (issued : G.ev j = .own t (t,n) 0 (.issue .bulkGroup))
    (ev : G.ev e = .unit j ⟨src,.read .weak (.feed .src) val⟩)
    (source : ∀ l ∈ src, ∃ b < 16384, (∃ a, (some a,Out.base g q+b) ∈ ps) ∧
      l = .byte Out.storage.name (some (t.1.val,none)) (Out.base g q+b-Out.storage.base)) :
    Drain w f G t i g q j e := by
  refine ⟨home,hi,warp,hg,hq,⟨point,⟨by simp [Exec.issueOf,ev],by simp [Exec.asyncOp,issued]⟩,
    .unit_read ev⟩,?_,_,_,ev⟩
  intro l hl
  simp only [Exec.In,Exec.fp,ev] at hl
  obtain ⟨b,hb,_,rfl⟩ := source _ hl
  refine ⟨Out.base g q+b-Out.storage.base,?_,?_,rfl⟩ <;>
    simp only [Out.base,Out.storage,oBase] <;> omega

namespace Context

variable (H : Context w f tape G)
include H

theorem write {a : Access Loc Empty .thread} (home : t.1 = w.home)
    (site : (vectors.lookup ((tape t).st n).pc).isSome)
    (ev : G.ev e = .own t (t,n) k (.acc a)) : Touch w f G e := by
  obtain ⟨_,m,x,eq,atN,hb⟩ := H.run.events.upTo.own_at ev
  cases eq
  obtain ⟨⟨g,r⟩,look⟩ := Option.isSome_iff_exists.mp site
  obtain ⟨hg,hr,z,hpc⟩ := vector_of look
  obtain ⟨lane,_,es,shape,len,comp⟩ := H.vector_record atN look
  have lt := (List.getElem?_eq_some_iff.mp atN).1
  have pc := (H.run.matrix.pc home lt).trans hpc
  have bounds := vector_bounds hg hr z
  obtain ⟨i,hi,pos⟩ := H.chart.position home lt (.inl ⟨lane,by omega⟩)
  rw [pc] at pos
  rw [shape] at hb
  cases k with
  | succ _ => simp at hb
  | zero =>
    change es[m]? = some (.acc a) at hb
    have small : m < 4 := len ▸ (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨v,hv⟩ := comp m small
    rw [hb] at hv
    cases hv
    exact .write (t := t) (i := i) (g := g) (r := r) (k := m) (z := z)
      ⟨home,hi,lane,hg,hr,small,n,v,lt,pos,ev⟩

theorem transfer {a : Access Loc E .unit} {z : Access Loc Nat .unit} {x : StepOut Loc}
    {name : E → Name (Thread ℓ) Loc} {u idx : Nat} {p : Out.Point} (home : t.1 = w.home)
    (visit : Out.Visit tape win v t n p ((tape t).st n).pc)
    (sent : Out.Sent ℓ d t (Out.choice (ℓ := ℓ) win t) p ((tape t).st n).pc x)
    (ev : G.ev e = .unit j a) (hit : G.In e l)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (atN : (runs t)[n]? = some x) (atK : (x.unit[u]?).bind (·[idx]?) = some z)
    (named : name e = .unit t n u idx) (tag : name j = .own t n 0 u)
    (eq : (⟨a.fp,a.op.mapR name⟩ : Access Loc _ .unit) = ⟨z.fp,z.op.mapR (.unit t n u)⟩) :
    Touch w f G e ∨ Out.Store G name tape win v l e := by
  cases sent with
  | scalar _ _ _ _ _ rec =>
    obtain ⟨_,_,rfl,_⟩ := rec
    simp at atK
  | tensor g q hg hq lane label rec =>
    obtain ⟨m,hm,ps,box,src,dst,val,rfl,source,target,-⟩ := rec
    obtain ⟨hpc,site⟩ := store_eq label
    have warp := lane.1
    have lt := (List.getElem?_eq_some_iff.mp atN).1
    obtain ⟨i,hi,pos⟩ := H.chart.position home lt
      (.inr ⟨warp,by rw [H.run.matrix.pc home lt]; exact site⟩)
    rw [H.run.matrix.pc home lt,hpc] at pos
    cases u with
    | succ _ => simp at atK
    | zero =>
      have issued := Prog.ev_own hn tag (x := .issue .bulkGroup) (by rw [ownAt,atN]; rfl)
      have point : At f G t (tail w i (storePC g q)) 0 j := ⟨n,_,lt,pos,issued⟩
      rcases idx with _|_|idx
      · obtain rfl : (⟨src,.read .weak (.feed .src) val⟩ : Access Loc Nat .unit) = z := Option.some.inj atK
        rw [Access.mapR_read eq] at ev
        left
        exact .drain (Drain.of_record home hi warp hg hq point issued ev source)
      · obtain rfl : (⟨dst,.copy 0⟩ : Access Loc Nat .unit) = z := Option.some.inj atK
        obtain ⟨_,rfl,_⟩ := Access.mapR_copy eq
        simp only [Exec.In,Exec.fp,ev] at hit
        right
        rw [hpc] at visit
        refine ⟨?_,?_,?_⟩
        · rw [named]
          exact .tensor visit hg lane ⟨m,hm,ps,box,target _ hit⟩
        · simp [Exec.Reads,Exec.acc?,ev,Op.reads]
        simp [Exec.obj,Exec.IsMbarInit,Exec.acc?,ev,Op.obj]
      · simp at atK

end Context
end Lachesis.FA4Clc.Proof.Output
