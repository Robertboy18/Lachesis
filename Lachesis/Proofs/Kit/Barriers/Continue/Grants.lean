import Proofs.Kit.Barriers.Handles.History
import Proofs.Kit.Barriers.Continue.Basic
import Proofs.Kit.Barriers.Continue.Range

/-!
# Progress for the two size-dependent allocation instructions

The grant can start at column zero. A deallocation must use the
address actually returned. Even at the end of a partial run, the
slot proof gives a preceding grant and its physical bounds.
-/

namespace Lachesis.Flow.Barriers.GrantSlot
open Front Prog Warp Exec.Protocol

def operation (z : Instr Nat) := z matches .alloc .. | .dealloc ..

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {x n : Src Nat} {width o k : Nat} {s : State}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {q : BarId} {Q : Type} [DecidableEq Q] {desc : Description Q}
  {g : Schedule Q LocalWord Nat} {finish : Q}

private def offer (e : Env Nat Loc) : Meet := (fun _ => none,.arrived 0,.arrived e.peers)

private theorem meeting {e : Env Nat Loc} {i : Instr Nat} {x : Nat}
    {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))}
    (mask : i.mask = some (.imm full)) (ok : (rest ()).isSome) :
    ∃ r u, tcStep e s i x (offer e) rest after = some (r,u) := by
  obtain ⟨stages,hit⟩ := Option.isSome_iff_exists.mp ok
  have h : (if e.leads then rest () else some []) = some (if e.leads then stages else []) := by
    rw [hit]
    split <;> rfl
  exact ⟨_,_,tcStep_some h mask rfl (by simp [offer,MeetOk,ArgOk,Offers.all])⟩

private theorem room (hu : nUnits width = some k) :
    k ≤ 16 ∧ (Val.tmem TmemState.init).fits 0 k := by
  unfold nUnits at hu
  split at hu
  · rename_i legal
    cases hu
    simp at legal
    rcases legal with rfl|rfl|rfl|rfl|rfl <;> decide
  contradiction

private theorem canGrant {addr} (unpaired : d.paired = false)
    (hx : s.val ((ℓ.prog d).env t) x = some addr)
    (hn : s.val ((ℓ.prog d).env t) n = some width)
    (hu : nUnits width = some k)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 addr).isSome) :
    Can ((ℓ.prog d).env t) s (.alloc x n) := by
  let e := (ℓ.prog d).env t
  obtain ⟨len,fit⟩ := room hu
  obtain ⟨_,slot⟩ := Option.isSome_iff_exists.mp space
  have pair : e.pair = none := env_pair unpaired t
  have sides : e.sides = some [.own] := by simp [Env.sides,pair]
  have span : e.span 0 128 (32*k) = some (rectangle t.1 0 128 (32*k)) :=
    locate_span ℓ d t.1 t.2 le_rfl (by omega)
  refine ⟨(offer e,.tmem TmemState.init,0,.unheld,.arrived e.peers,.arrived (e.peers+1),.leftover,false),?_⟩
  change s.val e x = _ at hx
  change s.val e n = _ at hn
  change e.bytes _ _ _ _ = _ at slot
  change ∃ r u, Instr.step e _ _ _ = some (r,u)
  simp [Instr.step,hn,hu,show e.alloc = some (.alloc t.1) from rfl,hx,slot,sides,pair,Side.own]
  exact meeting rfl (by simp [guard,fit,span,unitCols,tmemLanes])

private theorem canFree (unpaired : d.paired = false) (hx : s.val ((ℓ.prog d).env t) x = some (32*o))
    (hn : s.val ((ℓ.prog d).env t) n = some width)
    (hu : nUnits width = some k) (limit : o+k ≤ 16) :
    Can ((ℓ.prog d).env t) s (.dealloc x n) := by
  have span : ((ℓ.prog d).env t).span (32*o) 128 (32*k) = some (rectangle t.1 (32*o) 128 (32*k)) :=
    locate_span ℓ d t.1 t.2 le_rfl (by omega)
  refine ⟨(offer ((ℓ.prog d).env t),.tmem TmemState.init,.num 0,.leftover,false),?_⟩
  simp only [Instr.step,hx,hn,hu,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Env.peerWait_unpaired (env_pair unpaired t),Option.bind_eq_bind,Option.bind_some]
  exact meeting rfl (by simp [span,unitCols,tmemLanes])

/-- An allocation can choose column zero on the strength of the local
operand checks alone. Only deallocation needs the published handle. -/
theorem progress_of_free {remaining : Instr Nat → Bool} {fuel levels}
    (ready : desc.Evidence d g) (block : Blocks desc d ℓ v finish)
    (good : a.check desc d.body fuel levels)
    (size : (nUnits a.columns).isSome)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 a.address).isSome)
    (hr : (ℓ.prog d).Runs runs)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false)
    (free : ∀ {guard x n}, d.body[s.pc]? = some (guard,.dealloc x n) →
      guard.eval ((ℓ.prog d).env t) s = some true → Can ((ℓ.prog d).env t) s (.dealloc x n))
    (other : Operands.Needed (fun i => remaining i && !operation i) d ℓ t s) :
    Operands.Needed remaining d ℓ t s := by
  have watch := Watch.certified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  intro guard z here on need ns read
  by_cases op : operation z
  · cases z <;> try contradiction
    case alloc =>
      obtain ⟨_,values,pass⟩ := watch.atEnd block ready hr run live here on rfl
      obtain ⟨addr,m,hx,hn,rfl⟩ := mapM_two values
      have args : addr = a.address ∧ m = a.columns := by
        simpa [parameters] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2)
      obtain ⟨rfl,rfl⟩ := args
      obtain ⟨_,legal⟩ := Option.isSome_iff_exists.mp size
      exact canGrant block.unpaired hx hn legal space
    case dealloc => exact free here on
  exact other here on (by simp [op,need]) ns read

theorem progress {remaining : Instr Nat → Bool} {fuel levels}
    (ready : desc.Evidence d g) (block : Blocks desc d ℓ v finish)
    (good : a.check desc d.body fuel levels)
    (addr : ∀ t, a.address = (desc.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base+b)
    (size : (nUnits a.columns).isSome)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 a.address).isSome)
    (fresh : FreshBarrier d.body a.barrier a.grant q) (delivery : Delivers ℓ G)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false)
    (other : Operands.Needed (fun i => remaining i && !operation i) d ℓ t s) :
    Operands.Needed remaining d ℓ t s := by
  classical
  refine progress_of_free ready block good size space hr run live ?_ other
  intro guard x n here on
  have watch := Watch.certified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  obtain ⟨_,values,pass⟩ := watch.atEnd block ready hr run live here on rfl
  obtain ⟨m,hn,rfl⟩ := mapM_one values
  have args : (t.2.val/32 = a.issuer ∧ s.pc = a.free) ∧ m = a.columns := by
    simpa [parameters,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp pass).1
  obtain ⟨⟨role,pc⟩,rfl⟩ := args
  choose traces _ using fun u => of_run (hr.1 u).choose_spec
  obtain ⟨trace,rfl⟩ := of_run run
  let T := Function.update traces t trace
  have eq : T t = trace := Function.update_self ..
  have A := verified (tape := T) good block ready hr addr
  obtain ⟨_,line⟩ := A.lines.release
  rw [←pc,here] at line
  cases line
  have reg := A.register he adm fresh delivery (t := t) (i := (runs t).length) role le_rfl
  rw [eq] at reg
  obtain ⟨_,_,store,ret⟩ := reg live pc
  obtain ⟨o,k,h,rfl⟩ := A.stored he adm store
  have len := h.limit
  rw [Nat.mod_eq_of_lt (by omega)] at ret
  exact canFree (x := .reg a.dst) A.unpaired ret hn h.size len

end Lachesis.Flow.Barriers.GrantSlot
