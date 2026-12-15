import Proofs.FA4Clc.Output.Path

/-!
# Records at output sites

Use the lane number and actual store address from the operand
check. The model's element list fixes the four word accesses in
order. A completion wait, commit or proxy fence has one event.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread shared)
open FA4.Protocol (At)
open FA4.Staging (Vector vectorBase oBase word)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {g r i n : Nat} {x : StepOut Loc}

private theorem vector_step {s s' : State} {a : Src Nat} {xs : List (Src Nat)}
    (space : Footprints.Holds Out.storage d ℓ)
    (addr : s.val ((ℓ.prog d).env t) a = some (1024+vectorBase t.2 g r))
    (len : xs.length = 4) (step : Took ((ℓ.prog d).env t) s (.st .weak (.sp .shared) 4 a xs) x s') :
    Vector t.1 (vectorBase t.2 g r) x := by
  obtain ⟨⟨⟩,ok⟩ := step
  simp only [Instr.step,addr,len,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨ls,located,vs,hvs,rfl,_⟩ := ok
  obtain ⟨shape,_,_,single⟩ := space
  have fp := shared_elems (c := t.1) (t := t.2) shape single (.inl rfl)
    (show Out.storage.base ≤ 1024+vectorBase t.2 g r from Nat.le_add_right ..) located
  simp only [Out.storage,Nat.add_sub_cancel_left] at fp
  change ls = (List.range 4).map (word t.1 (vectorBase t.2 g r)) at fp
  subst ls
  have hv := (mapM_getElem? hvs).1.trans len
  refine ⟨rfl,_,rfl,by simp [hv],?_⟩
  intro k hk
  have hkv : k < vs.length := by omega
  exact ⟨vs[k] % 2 ^ (8*4),by simp [hk,hkv]⟩

private theorem marker_step {env : Env Nat Loc} {s s' : State} {l : Flow.Line} {e : Ev Loc}
    (step : Valid env s x s') (line : env.code[s.pc]? = some l) (atPC : marker l = some e) :
    x = ⟨[[e]],[]⟩ := by
  unfold marker at atPC
  split at atPC <;> try contradiction
  all_goals
    cases atPC
    obtain ⟨⟨⟩,h⟩ := Flow.took line rfl step.fault step
    cases h
    rfl

namespace Context

variable (H : Context w f tape G)
include H

theorem vector_record (atN : (runs t)[n]? = some x)
    (look : vectors.lookup ((tape t).st n).pc = some (g,r)) :
    t.2.val/128 = 2 ∧ Vector t.1 (vectorBase t.2 g r) x := by
  have lt := (List.getElem?_eq_some_iff.mp atN).1
  obtain ⟨_,a,b,c,y,z,line⟩ := vector_line H.code (Realizable.Layout.lookup_mem look)
  obtain ⟨args,read,ok⟩ := H.observed lt line rfl rfl
  change [a,Src.reg 0].mapM (((tape t).st n).val ((ℓ.prog d).env t)) = some args at read
  obtain ⟨addr,id,ha,ht,rfl⟩ := Warp.mapM_two read
  have tid := lane_number (tape := tape) H.code H.block lt
  obtain rfl : id = t.2.val := Option.some.inj (ht.symm.trans tid)
  simp only [watch,look,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2] at ha
  have step := (tape t).step atN
  exact ⟨ok.1,vector_step H.run.space ha rfl
    (Flow.took (e := (ℓ.prog d).env t) (s := (tape t).st n) line rfl step.fault step)⟩

theorem mark {pc : Nat} {e : Ev Loc} (home : t.1 = w.home) (hm : (pc,e) ∈ marks)
    (done : f.reached t (tail w i pc)) :
    ∃ a n, At f G t (tail w i pc) 0 a ∧ G.ev a = .own t (t,n) 0 e := by
  obtain ⟨n,hn,pos⟩ := done
  have atN := List.getElem?_eq_getElem hn
  have hp : ((tape t).st n).pc = pc := (H.run.matrix.pc home hn).symm.trans (congrArg Point.pc pos)
  rw [← hp] at hm
  obtain ⟨l,line,take⟩ := Option.bind_eq_some_iff.mp (marked_line H.code hm)
  have eq := marker_step ((tape t).step atN) line take
  obtain ⟨a,ha⟩ := H.run.events.own_of (k := 0) (j := 0) (x := e) atN (by rw [eq]; rfl)
  exact ⟨a,n,⟨n,_,hn,pos,ha⟩,ha⟩

end Context
end Lachesis.FA4Clc.Proof.Output
