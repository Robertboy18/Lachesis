import Proofs.FA4Clc.Output.Frame

/-!
# The statistic registers across all loop edges

A branch can repeat the masked loop, enter or repeat the unmasked
loop, or proceed to the final stores. The recorded stream singles
out the first such destination in the running thread.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ}
  {r s : FA4.Out.Row} {l p : Nat}

namespace Back
open Paths (Row rowAt)

def inside (k : Nat) : Bool :=
  (2827 ≤ k && k < 2859) || (4244 ≤ k && k < 4273) || (5197 ≤ k && k < 5203)

def stop (k : Nat) : Bool := k == 2859 || k == 4273 || k == 5203

def saved (k : Nat) : Nat :=
  if k == 4250 || (2841 ≤ k && k ≤ 2859) then 2758 else if k == 5202 || (4256 ≤ k && k ≤ 4273) then 4453 else 1870

def copies (k : Nat) : List Nat := [1870,saved k]

theorem routes (hd : decodeKernelText text = .ok d) :
    Tape.routes d.body inside stop copies ∧ Tape.routes d.body inside stop (fun _ => [2746]) := by
  have h : (decodeKernelText text).toOption.map (fun d =>
    Tape.routes d.body inside stop copies && Tape.routes d.body inside stop (fun _ => [2746])) =
    some true := by native_decide
  exact Bool.and_eq_true_iff.mp (FA4.of_decode h hd)

private def destination : Row → Nat
  | .more m _ => if m then 2859 else 4273
  | .tail _ => 5203
  | _ => 0

private theorem single {m : Nat} {won : Bool} {q : Row} (lo : m/32 < 8)
    (mem : p ∈ q.pcs m won) (hp : stop p) : p = destination q := by
  have test : (Paths.rows ++ [Row.more true true]).all fun a => [false,true].all fun b =>
      (a.pcs 0 b).all fun k => !stop k || k == destination a := by native_decide
  have eq : q.pcs m won = q.pcs 0 won := by
    cases q <;> simp [Row.pcs,Row.sync,Row.extra,Routing.prologue,Routing.peel,
      Routing.repeatKey,Routing.tail,Routing.draining,lo]
  rw [eq] at mem
  have ok : q ∈ Paths.rows ++ [Row.more true true] := by
    cases q with
    | more a b =>
      cases a <;> cases b <;> decide
    | tail a => cases a <;> decide
    | _ => decide
  simpa [hp] using List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp test _ ok) won (by cases won <;> simp)) p mem

theorem unique (hb : Matrix.Soft b t) {won : Bool} {q : FA4.Point}
    (mem : Paths.listed w t.2 won q) (hq : stop q.pc)
    (dst : Paths.listed w t.2 won (b.afterKey p)) (hp : stop p)
    (lo : b.atKey b.stage.wait < q) (hi : q < b.afterKey p) : False := by
  have low : t.2.val/32 < 8 := by have := hb.low; omega
  have last := single low dst.2 hp
  obtain ⟨u,z,k⟩ := q
  change FA4.Point.Lt _ _ at lo hi
  simp only [FA4.Point.Lt,Block.atKey,Block.afterKey] at lo hi
  obtain rfl : b.tile+1 = u := by omega
  have atK := single low mem.2 hq
  rcases show z = b.z ∨ z = b.z+1 by omega with rfl|rfl
  · have ht := Nat.le_of_lt_succ b.ht
    have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
    have : destination (rowAt w b.tile b.z) ≤ b.stage.wait := by
      by_cases head : b.z = 0 <;> by_cases small : b.z ≤ w.masks b.tile <;>
        simp [rowAt,ht,hz,head,small,destination,Block.stage,Stage.wait,Stage.pick]
    omega
  omega

theorem mark (hp : stop p) : Paths.recorder.keep p := by
  simp only [stop,Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with (rfl|rfl)|rfl <;> native_decide

end Back

theorem TileRun.entered (H : TileRun w f tape G) (home : t.1 = w.home)
    (hit : n < (runs t).length) (mark : Paths.recorder.keep (f.pos t n).pc) :
    Paths.listed w t.2 (f.wins t) (f.pos t n) := by
  obtain ⟨_,_,eq,A,-⟩ := H.path
  have mem := A.entered hit mark
  rw [home,← eq] at mem
  exact mem

open Back

theorem Boundary.carry (e : Boundary b f (tape t) n j s) (H : TileRun w f tape G)
    (hb : Matrix.Soft b t) (hl : l < (runs t).length) (pos : f.pos t l = b.afterKey p)
    (dst : Paths.listed w t.2 (f.wins t) (b.afterKey p)) (hp : stop p) :
    ((tape t).st l).regs (saved p) = some s.m ∧ ((tape t).st l).regs 2746 = some s.sum := by
  let u := j+b.stage.len
  have V := e.visit
  have hj : j < (runs t).length := lt_of_le_of_lt (Nat.le_add_right ..) V.live
  have hpl : ((tape t).st l).pc = p := H.pc hl pos
  have hjl : j < l := by
    apply (f.lt hj hl).mp
    rw [V.waitPos,pos]
    exact .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩
  have hu : u < l := by
    by_contra! h
    have pc := V.pc (l-j) (by unfold u at h; omega)
    rw [Nat.add_sub_of_le hjl.le,hpl] at pc
    unfold u at h
    cases he : b.stage <;> rw [he] at pc h <;>
      simp [stop,Stage.len,Stage.first,Stage.wait,Stage.pick] at hp pc h <;> omega
  have pc : ((tape t).st u).pc = b.stage.wait+b.stage.len := V.pc _ le_rfl
  have start : inside ((tape t).st u).pc := by rw [pc]; cases b.stage <;> decide
  have before (k) (hk : u < k) (hk' : k < l) : ¬stop ((tape t).st k).pc := by
    have hit := lt_trans hk' hl
    rw [H.pc hit rfl]
    intro h
    have lo := f.mono hit (show j < k by unfold u at hk; omega)
    have hi := f.mono hl hk'
    rw [V.waitPos] at lo
    rw [pos] at hi
    exact unique hb (H.entered hb.home hit (mark h)) h dst hp lo hi
  obtain ⟨hm,hs⟩ := Back.routes H.decode
  have m := ((tape t).transport hm hu.le hl start before (v:=s.m) (by
    rw [copies,pc,show saved (b.stage.wait+b.stage.len) = 1870 by cases b.stage <;> decide]
    simpa using e.max)).2
  rw [hpl] at m
  exact ⟨m _ (by simp [copies]),((tape t).transport hs hu.le hl start before (v:=s.sum)
    (by simpa using e.sum)).2 _ (by simp)⟩

variable {H : TileRun w f tape G} {R : AtRow w b.tile i h a}

theorem Iteration.link (A : Iteration H b t R r) {hz : b.z+1 < 1+w.extra b.tile}
    (B : Iteration H (b.next hz) t R s) : s.old = r.m ∧ s.prev = r.sum := by
  obtain ⟨_,_,out⟩ := A.registers
  obtain ⟨_,_,entry⟩ := B.registers
  have hn : (b.next hz).z ≠ 0 := Nat.succ_ne_zero _
  have stopAt : stop (b.next hz).stage.start := by
    simp only [Block.stage,hn,ite_false]; split <;> decide
  obtain ⟨hm,hs⟩ := out.carry H A.soft entry.visit.hit entry.visit.entry (B.soft.sites _).1 stopAt
  rw [show saved (b.next hz).stage.start = (b.next hz).stage.spec.old by
    simp only [Block.stage,hn,ite_false]; split <;> decide] at hm
  obtain ⟨h₁,h₂⟩ := entry.read hn
  exact ⟨Option.some.inj (h₁.symm.trans hm),Option.some.inj (h₂.symm.trans hs)⟩

#print axioms Iteration.link
end Lachesis.FA4Clc.Proof
