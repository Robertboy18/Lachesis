import Proofs.FA4Clc.Output.History
import Proofs.FA4Clc.Output.Access
import Mathlib.Order.Preorder.Finite

/-!
# The elected lane's store on the requested visit

A fixed transfer PC is reached once in each tile of this CTA.
Its mailbox turn strictly increases at each occurrence. As a map of
the same finite interval into itself this is the identity. Thus the
coordinates from the continuation proof describe this tile, including
when the CTA took its work through cancellation.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {g q i : Nat} {t : Thread ℓ} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Mailbox.Stream}

private theorem store_line (hd : decodeKernelText text = .ok d) (hg : g < 2) (hq : q < 2) :
    ∃ a op, d.body[storePC g q]? = some (a,op) ∧ (Out.sources op).isSome := by
  have cert : (decodeKernelText text).toOption.map (fun d =>
    (List.range 2).all fun g => (List.range 2).all fun q =>
      d.body[storePC g q]?.any fun l => (Out.sources l.2).isSome) = some true := by native_decide
  have pass := (List.all_eq_true.mp
    (List.all_eq_true.mp (FA4.of_decode cert hd) g (List.mem_range.mpr hg)) q (List.mem_range.mpr hq))
  simp only [Option.any_eq_true] at pass
  obtain ⟨⟨a,op⟩,line,h⟩ := pass
  exact ⟨a,op,line,h⟩

private theorem transfer (H : TileRun w f tape G)
    (plan : w = Work.ofStream (ℓ:=ℓ) w.home (v w.home))
    (path : Paths.ProfileOf tape win v f) (out : Out.Trace G tape win v)
    (home : t.1 = w.home) (warp : t.2.val/32 = 13) (won : f.wins t)
    (hg : g < 2) (hq : q < 2) (hi : i ≤ w.stream.extra) :
    ∃ n x p, (runs t)[n]? = some x ∧ f.pos t n = tail w i (storePC g q) ∧
      Out.Visit tape win v t n p (storePC g q) ∧
      Out.Sent ℓ d t (Out.choice (ℓ:=ℓ) win t) p (storePC g q) x := by
  have site : storePC g q ∈ [249,252,257,259] := by
    unfold storePC
    split_ifs <;> simp <;> omega
  have listed : Paths.listed w t.2 (f.wins t) (tail w i (storePC g q)) := by
    refine ⟨.inl ⟨hi,by omega⟩,?_⟩
    apply List.mem_mergeSort.mpr
    apply List.mem_append_right
    simp only [Paths.rowAt,hi,↓reduceIte,show 1+w.extra i ≠ 0 by omega,
      show ¬1+w.extra i ≤ w.extra i by omega,Paths.Row.extra,warp]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with eq|eq|eq|eq <;> simp [eq]
  obtain ⟨n,hn,pos⟩ := H.listed home listed
  obtain ⟨a,op,line,look⟩ := store_line H.decode hg hq
  have seen := path.seen plan home hn pos listed line
  have yes : (Paths.values w t.2 (f.wins t) (tail w i (storePC g q))).isSome := by
    rw [won]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with eq|eq|eq|eq <;> rw [eq] <;> rfl
  have active : a.eval ((ℓ.prog d).env t) ((tape t).st n) = some true := by
    rw [← seen] at yes
    split at yes
    · assumption
    contradiction
  have pc : ((tape t).st n).pc = storePC g q := H.pc hn pos
  rw [← pc] at line
  obtain ⟨_,checked⟩ := H.checked
  have hit := List.getElem?_eq_getElem hn
  obtain ⟨p,visit,sent⟩ := Out.issued H.decode H.contract checked out hit line active look
  rw [pc] at visit sent
  exact ⟨n,_,p,hit,pos,visit,sent⟩

theorem sent (H : TileRun w f tape G) (home : t.1 = w.home)
    (warp : t.2.val/32 = 13) (won : f.wins t) (hg : g < 2) (hq : q < 2) (hi : i ≤ w.stream.extra) :
    ∃ n x, (runs t)[n]? = some x ∧ f.pos t n = tail w i (storePC g q) ∧
      ∃ m ∈ FA4.mapAt ℓ d 8, ∃ ps, m.bytes
        (Out.tile ℓ (w.stream.tile (ℓ:=ℓ) w.home i) g q) (Out.base g q) = some ps ∧
        Tiles.Shipped ℓ d Out.storage t.1 t.2 (Out.base g q) 16384 ps x := by
  obtain ⟨win,v,plan,path,out⟩ := H.path
  have stream : v t.1 = w.stream := by
    rw [home]
    exact (congrArg Work.stream plan).symm
  choose n x p facts using fun j : Fin (w.stream.extra+1) =>
    transfer H plan path out home warp won hg hq (Nat.le_of_lt_succ j.isLt)
  let turn (j : Fin (w.stream.extra+1)) : Fin (w.stream.extra+1) :=
    ⟨Out.stepAt tape win t (n j),by
      have bound := (facts j).2.2.1.turn
      rw [stream] at bound
      exact Nat.lt_succ_of_le bound⟩
  have inc : StrictMono turn := by
    intro j k lt
    have left := (facts j).2.2.1
    have right := (facts k).2.2.1
    apply left.before out right
    apply (f.lt left.reached right.reached).mp
    rw [(facts j).2.1,(facts k).2.1]
    exact .inl (Nat.succ_lt_succ lt)
  let j : Fin (w.stream.extra+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have atI : Out.stepAt tape win t (n j) = i := congrArg Fin.val (inc.apply_eq (x:=j))
  obtain ⟨hit,pos,visit,sent⟩ := facts j
  have atP := visit.tile
  rw [Out.point,atI,stream,home] at atP
  rw [← atP] at sent
  refine ⟨_,_,hit,pos,?_⟩
  cases sent with
  | scalar _ _ _ site => unfold storePC at site; split_ifs at site <;> omega
  | tensor k l hk hl _ site record =>
    have eq := (store_eq site).1
    have same : g = k ∧ q = l := by
      unfold storePC at eq
      split_ifs at eq <;> omega
    obtain ⟨rfl,rfl⟩ := same
    exact record

#print axioms sent
end Lachesis.FA4Clc.Proof.Output
