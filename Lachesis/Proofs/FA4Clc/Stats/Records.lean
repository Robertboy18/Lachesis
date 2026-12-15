import Proofs.FA4Clc.Stats.Access
import Proofs.Kit.Barriers.Continue.Inward

/-!
# The scalar accesses at the recorded addresses

The instruction selects a single four-byte word. The address
comes from the lane's operands at that visit and the shared
window is the one checked for the tensor transfers.
-/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow Flow.Barriers
open FA4 (Thread Point Profile four)
open FA4.Stats (Request)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c : Cell w} {r : StepOut Loc} {n : Nat} {wr : Bool}

private def allowed : Bool → Instr Nat → Bool
  | false => fun i => (i matches .ld .weak (.sp .shared) 4 [_] _)
  | true => fun i => i matches .st .weak (.sp .shared) 4 _ [_]

private theorem decoded :
    (decodeKernelText text).toOption.map (fun d => sites.all fun pc =>
      (d.body[pc]?).any fun (g,i) => g.isNone && allowed ((Paths.scalar 0 pc).any (·.write)) i) =
        some true := by native_decide

theorem Cell.listed (c : Cell w) (wr : Bool) :
    (c.point wr).pc ∈ sites ∧ (Paths.scalar 0 (c.point wr).pc).any (·.write) = wr := by
  have hb := c.bound
  rcases (show c.row/128 = 0 ∨ c.row/128 = 1 by omega) with hg|hg <;>
    cases wr <;> cases he : c.extra <;> by_cases ht : c.z+1 = 1+w.extra c.i <;>
    by_cases hm : c.z+1 ≤ w.masks c.i <;> simp [point,sites,hg,he,ht,hm,Paths.scalar]

private theorem bytes (space : Footprints.Holds Out.storage d ℓ) (t : Thread ℓ) (c : Cell w) :
    ((ℓ.prog d).env t).bytes (.sp .shared) 4 4 (1024+c.addr) = some (four t.1 c.addr) := by
  have := c.bounds
  have fits : Footprints.fits Out.storage (1024+c.addr) 4 := by
    simp [Footprints.fits,Out.storage,PTX.ctaSharedWindow]
    omega
  simpa only [Out.storage,Nat.add_sub_cancel_left,Mailbox.span,four,FA4.shared] using!
    Footprints.atBytes (c := t.1) (t := t.2) space (Or.inl rfl) fits

variable {s s' : State} {env : Env Nat Loc} {a x : Src Nat} {dst b : Nat}

private theorem load (get : (Paths.args (.ld .weak (.sp .shared) 4 [dst] a)).mapM (s.val env) =
      some [1024+(c.request false).addr])
    (loc : env.bytes (.sp .shared) 4 4 (1024+c.addr) = some (four b c.addr))
    (taken : Took env s (.ld .weak (.sp .shared) 4 [dst] a) r s') :
    (c.request false).record b r := by
  change [a].mapM (s.val env) = some [1024+c.addr] at get
  have atWord : s.val env a = some (1024+c.addr) := (mapM_head.mp get).1
  have elem : env.elems (.sp .shared) 4 1 (1024+c.addr) = some [four b c.addr] := by
    rw [Env.elems_one,loc,Option.map_some]
  obtain ⟨cs,h⟩ := taken
  simp only [Instr.step,loadStep,atWord,List.length_singleton,elem,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨⟩,hg,hrecord,_⟩ := h
  obtain ⟨hlen,_⟩ := (Option.guard_eq_some' _).mp hg
  obtain ⟨⟨v,y⟩,rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨v,hrecord.symm⟩

private theorem store (get : (Paths.args (.st .weak (.sp .shared) 4 a [x])).mapM (s.val env) =
      some [1024+(c.request true).addr])
    (loc : env.bytes (.sp .shared) 4 4 (1024+c.addr) = some (four b c.addr))
    (taken : Took env s (.st .weak (.sp .shared) 4 a [x]) r s') :
    (c.request true).record b r := by
  change [a].mapM (s.val env) = some [1024+c.addr] at get
  have atWord : s.val env a = some (1024+c.addr) := (mapM_head.mp get).1
  obtain ⟨⟨⟩,h⟩ := taken
  cases hx : s.val env x with
  | none => simp [Instr.step,atWord,Env.elems_one,loc,hx,Option.pure_def] at h
  | some v =>
    have eq : Instr.step env s (.st .weak (.sp .shared) 4 a [x]) () =
        some (⟨[[.acc ⟨four b c.addr,.write .weak (v % 2 ^ 32)⟩]], []⟩,s.adv) := by
      simp [Instr.step,atWord,Env.elems_one,loc,hx,Option.pure_def]
    rw [eq] at h
    exact ⟨_,(Prod.mk.inj (Option.some.inj h)).1.symm⟩

set_option maxRecDepth 4096 in
theorem Execution.record (H : Execution w f tape G) (hd : decodeKernelText text = .ok d)
    (hr : (runs t)[n]? = some r) (hu : c.Uses t wr) (hp : f.pos t n = c.point wr) :
    (c.request wr).record t.1 r := by
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨mem,dir⟩ := c.listed wr
  have entry := List.all_eq_true.mp (FA4.of_decode decoded hd) _ mem
  simp only [Option.any_eq_true] at entry
  obtain ⟨⟨mask,i⟩,line,ok⟩ := entry
  obtain ⟨hg,cmd⟩ := Bool.and_eq_true_iff.mp ok
  obtain rfl : mask = none := Option.isNone_iff_eq_none.mp hg
  rw [dir] at cmd
  rw [← hp,H.input.matrix.matrix.pc hu.1 lt] at line
  have get := H.address lt hu hp line
  have step := (tape t).step hr
  have taken := Flow.took (e := (ℓ.prog d).env t) (s := (tape t).st n) line rfl step.fault step
  have loc := bytes H.input.matrix.space t c
  cases wr <;> simp only [allowed] at cmd <;> split at cmd <;> try exact (Bool.false_ne_true cmd).elim
  · exact load get loc taken
  exact store get loc taken

end Lachesis.FA4Clc.Proof.Stats
