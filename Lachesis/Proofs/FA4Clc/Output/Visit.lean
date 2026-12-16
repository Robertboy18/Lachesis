import Proofs.FA4Clc.Output.History
import Proofs.FA4Clc.Output.Sources

/-! # Locating the two straight segments of a causal softmax visit -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j k h a : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t}

open Paths (Row rowAt)

def Block.stage (b : Block w) : Stage :=
  if b.z = 0 then .peel else if b.z ≤ w.masks b.tile then .masked else .plain

theorem Block.pick (b : Block w) (p m r : Nat) : b.stage.pick p m r = b.softPC p m r := by
  unfold stage softPC
  split_ifs <;> rfl

theorem Block.first (b : Block w) : b.stage.first = (b.z == 0) := by
  by_cases h : b.z = 0 <;> simp [stage,Stage.first,h]
  split <;> decide

theorem Matrix.Soft.low (hb : Matrix.Soft b t) : t.2.val < 256 := by
  have := b.hg; have := hb.group; omega

theorem Matrix.Soft.tail (hb : Matrix.Soft b t) (won : Bool) :
    Paths.listed w t.2 won (b.tail 5203) := by
  have hi := Nat.le_of_lt_succ b.ht
  have lo : t.2.val/32 < 8 := by have := hb.low; omega
  refine ⟨.inl ⟨hi,by omega⟩,?_⟩
  simp [Row.pcs,rowAt,hi,
    show ¬1+w.extra b.tile ≤ w.extra b.tile by omega,Row.extra,lo]

theorem Matrix.Soft.sites (hb : Matrix.Soft b t) (won : Bool) :
    Paths.listed w t.2 won (b.atKey b.stage.start) ∧
    Paths.listed w t.2 won (b.atKey (b.stage.start+b.stage.span)) ∧
    Paths.listed w t.2 won (b.atKey b.stage.wait) := by
  have hi := Nat.le_of_lt_succ b.ht
  have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
  have lo : t.2.val/32 < 8 := by have := hb.low; omega
  have first (s p : Nat) : s ∈ Paths.soft s p :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),by simp⟩)
  have last (s p : Nat) : p + 34 ∈ Paths.soft s p := List.mem_append_left _ (by simp)
  have mid : Routing.visits w b.tile b.z := .inl ⟨hi,hz.step⟩
  refine ⟨⟨mid,?_⟩,⟨mid,?_⟩,mid,?_⟩
  all_goals
    by_cases head : b.z = 0 <;> by_cases small : b.z ≤ w.masks b.tile <;>
      simp [Row.pcs,rowAt,hi,hz,head,small,Block.stage,Row.extra,lo,Row.sync,
        Routing.peel,Routing.repeatKey,Stage.start,Stage.span,Stage.wait,Stage.pick,first,last]

structure Visit (b : Block w) (f : Profile ℓ runs) (x : FA4.ThreadTape d runs t)
    (n j : Nat) : Prop where
  before : n + b.stage.span < (runs t).length
  path : Origin.Segment x n (b.stage.scores d)
  atPos : ∀ k ≤ b.stage.span, f.pos t (n+k) = b.atKey (b.stage.start+k)
  waitPos : f.pos t j = b.atKey b.stage.wait
  live : j + b.stage.len < (runs t).length
  pc : ∀ k ≤ b.stage.len, (x.st (j+k)).pc = b.stage.wait+k
  reduction : Origin.Segment x j (b.stage.reduce d)

theorem Visit.entry (V : Visit b f x n j) : f.pos t n = b.atKey b.stage.start := by
  simpa using V.atPos 0 (Nat.zero_le _)

theorem Visit.hit (V : Visit b f x n j) : n < (runs t).length :=
  lt_of_le_of_lt (Nat.le_add_right ..) V.before

theorem TileRun.visit (H : TileRun w f tape G) (hb : Matrix.Soft b t) :
    ∃ n j, Visit b f (tape t) n j := by
  obtain ⟨a,c,r⟩ := hb.sites (f.wins t)
  obtain ⟨n,hn,ha⟩ := H.listed hb.home a
  obtain ⟨m,hm,hc⟩ := H.listed hb.home c
  obtain ⟨j,hj,hr⟩ := H.listed hb.home r
  obtain ⟨l,hl,he⟩ := H.listed hb.home (hb.tail _)
  have check := Stage.checked H.decode b.stage
  simp only [Stage.check,Bool.and_eq_true] at check
  obtain ⟨h,path,ps⟩ := FA4.Out.Softmax.indexed (x:=tape t) (f:=f) (tile:=b.tile+1) (z:=b.z)
    (fun hit => H.pc hit rfl) check.1.1.1.1 (by cases b.stage <;> decide) hn hm ha hc
  have hjl : j < l := by
    apply (f.lt hj hl).mp
    rw [hr,he]
    exact .inr ⟨rfl,.inl b.hz⟩
  obtain ⟨hle,hpc,red⟩ := (tape t).span check.1.1.1.2 hjl hl (H.pc hj hr) (by
    rw [H.pc hl he]
    change ∀ k < b.stage.len, 5203 ≠ b.stage.wait+k
    cases b.stage <;> simp [Stage.wait,Stage.pick,Stage.len,Stage.first] <;> omega)
  exact ⟨n,j,h,path,ps,hr,lt_of_le_of_lt hle hl,hpc,red⟩

#print axioms TileRun.visit
end Lachesis.FA4Clc.Proof
