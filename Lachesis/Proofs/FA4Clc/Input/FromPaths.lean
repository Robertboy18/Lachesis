import Proofs.FA4Clc.Input.Access
import Proofs.FA4Clc.Paths.Visits
import Proofs.FA4Clc.Routing.Protocol

/-!
# The input loads on the path of a CTA

Only the elected loader has input copies in its synchronization
list. The peel includes the two query halves. Subsequent visits
have just the K and V transfers. The operand check uses the key
cursor modulo six, enough to recover the shared address.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Point Thread Profile)

variable {ℓ : KLaunch} {w : Work ℓ} {i z pc t : Nat} {won : Bool}

/-- Every decoded input transfer has a destination in the operand table. -/
private theorem observed :
    (decodeKernelText text).toOption.map (fun d => d.body.zipIdx.all fun ((_,i),pc) =>
      !(i matches .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some _) none false) ||
        (Paths.source 0 pc).isSome) = some true := by native_decide

private theorem roles :
    ∀ (a : Fin 16) (won masked lead : Bool),
      (∀ pc ∈ Routing.prologue a ++ Routing.tail a won lead ++ Routing.draining a won,
        (Paths.source 0 pc).isSome = false) ∧
      (∀ pc ∈ Routing.peel a won ++ Routing.repeatKey a won masked,
        (Paths.source 0 pc).isSome → a.val = 14 ∧ won) := by native_decide

set_option maxHeartbeats 1000000 in
/-- Selecting the input transfers from the actual list gives the two
boxes of each batch, in order. -/
private theorem at_key (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i) (masked : Bool)
    (mem : pc ∈ if z = 0 then Routing.peel 14 true else Routing.repeatKey 14 true masked)
    (copy : (Paths.source 0 pc).isSome) :
    ∃ b : Batch w, ∃ u, u < 2 ∧ (⟨i+1,z,pc⟩ : Point) = b.load u := by
  have hit : pc ∈ (if z = 0 then Routing.peel 14 true else Routing.repeatKey 14 true masked).filter
      (fun x => (Paths.source 0 x).isSome) := List.mem_filter.mpr ⟨mem,copy⟩
  let k : Batch w := ⟨i,z,.kv false,hi,show z < 1+w.extra i by omega⟩
  let v : Batch w := ⟨i,z,.kv true,hi,show z < 1+w.extra i by omega⟩
  have groups : ∃ bs : List (Batch w), (∀ b ∈ bs, b.i = i ∧ b.z = z) ∧
      pc ∈ bs.flatMap (fun b => [(b.load 0).pc,(b.load 1).pc]) := by
    cases z with
    | zero =>
      let q₀ : Batch w := ⟨i,0,.q 0,hi,by decide,rfl⟩
      let q₁ : Batch w := ⟨i,0,.q 1,hi,by decide,rfl⟩
      exact ⟨[k,q₀,q₁,v],by simp [k,q₀,q₁,v],hit⟩
    | succ z => exact ⟨[k,v],by simp [k,v],hit⟩
  obtain ⟨bs,each,codes⟩ := groups
  obtain ⟨b,hb,hpc⟩ := List.mem_flatMap.mp codes
  obtain ⟨a,bz⟩ := each b hb
  rcases List.mem_cons.mp hpc with h|h
  · exact ⟨b,0,by decide,by rw [h,← a,← bz] <;> rfl⟩
  exact ⟨b,1,by decide,by rw [List.mem_singleton.mp h,← a,← bz] <;> rfl⟩

private theorem position {p : Point} (lt : t < 512) (mem : Routing.marked w t won p)
    (copy : (Paths.source 0 p.pc).isSome) :
    ∃ b : Batch w, ∃ u, u < 2 ∧ t/32 = 14 ∧ won ∧ p = b.load u := by
  let a : Fin 16 := ⟨t/32,by omega⟩
  have other := (roles a won false (t%32 == 0)).1
  obtain ⟨_|i,z,pc⟩ := p
  · exact False.elim (Bool.false_ne_true ((other _ (List.mem_append_left _
      (List.mem_append_left _ mem.2))).symm.trans copy))
  rcases mem.1 with ⟨hi,hz⟩|⟨rfl,rfl⟩
  · have key : z ≤ w.extra i := by
      by_contra bad
      obtain rfl : z = w.extra i+1 := by omega
      have tail := (Routing.marked_tail hi).mp mem
      exact Bool.false_ne_true ((other _ (List.mem_append_left _
        (List.mem_append_right _ tail))).symm.trans copy)
    let mask := decide (z ≤ w.masks i)
    have atKey : pc ∈ if z = 0 then Routing.peel (t/32) won
        else Routing.repeatKey (t/32) won mask := by
      cases z with
      | zero => exact (Routing.marked_peel hi).mp mem
      | succ z => exact (Routing.marked_key hi (show z < w.extra i from key)).mp mem
    have either : pc ∈ Routing.peel a won ++ Routing.repeatKey a won mask := by
      split at atKey
      · exact List.mem_append_left _ atKey
      exact List.mem_append_right _ atKey
    obtain ⟨warp,yes⟩ := (roles a won mask false).2 pc either copy
    change t/32 = 14 at warp
    rw [warp,yes] at atKey
    obtain ⟨b,u,hu,eq⟩ := at_key hi key mask atKey copy
    exact ⟨b,u,hu,warp,yes,eq⟩
  have off := other _ (List.mem_append_right _ (Routing.marked_drain.mp mem))
  exact False.elim (Bool.false_ne_true (off.symm.trans copy))

private theorem destination (b : Batch w) {u : Nat} (hu : u < 2) (t : Nat) (won : Bool) :
    Paths.values w t won (b.load u) = some [1024+b.base+16384*u] := by
  have even (k : Nat) : (2*(k%6))%3 = (2*k)%3 := by omega
  have odd (k : Nat) : (2*(k%6)+1)%3 = (2*k+1)%3 := by omega
  obtain ⟨i,z,s,hi,ok⟩ := b
  cases s with
  | q g =>
    obtain ⟨hg,rfl⟩ := ok
    rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> rfl
  | kv a =>
    cases a <;> cases z <;> rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      simp [Batch.load,Batch.base,Batch.index,Paths.values,Paths.data,Paths.source,even,odd]

variable {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {g : Schedule Cut LocalWord Nat}

theorem Execution.ofPaths (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1))
    (checked : Checked d g) (H : Paths.ProfileOf tape win v f)
    (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home))
    (matrix : Matrix.Execution w f tape G) (flow : Routing.Handoffs f (Routing.Site w f) G) :
    Execution w f tape G := by
  refine ⟨matrix,flow,?_,?_⟩
  · intro t p s site
    exact ⟨H.earlier home site.1 (Paths.listed_sync site.2.1),site.instruction hd block checked⟩
  intro t n mask dst src cs mb atC hit line active
  have mem := H.used hd block hit line (by intro h; cases h)
  have here : Work.ofStream (ℓ := ℓ) t.1 (v t.1) = w := by rw [atC]; exact home.symm
  rw [here] at mem
  rw [← H.pc hit] at line
  have copy := List.all_eq_true.mp (FA4.of_decode observed hd) _
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  change (Paths.source 0 (f.pos t n).pc).isSome = true at copy
  have lt : t.2.val < 512 := Nat.lt_of_lt_of_eq t.2.isLt matrix.threads
  obtain ⟨b,u,hu,warp,yes,pos⟩ := position lt mem copy
  refine ⟨b,u,hu,warp,yes,pos,?_⟩
  have read := H.seen home atC hit rfl (Paths.listed_sync mem) line
  rw [if_pos active,pos,destination b hu] at read
  change [dst].mapM (((tape t).st n).val ((ℓ.prog d).env t)) =
    some [1024+b.base+16384*u] at read
  exact (mapM_head.mp read).1

end Lachesis.FA4Clc.Proof.Input
