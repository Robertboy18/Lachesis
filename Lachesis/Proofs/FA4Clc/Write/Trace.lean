import Proofs.FA4Clc.Write.Checked
import Proofs.FA4Clc.Write.Rows

/-! # Output instructions at any position, including the next unperformed one -/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front Exec.Protocol
variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}

def stepAt (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :=
  current (tape t) (description.crew.memberAt (ℓ := ℓ) win t).inp (.mb 2336)

def choice (win : Nat → Nat → Fin 32) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :=
  t.2.val%32 == (win t.1 (t.2.val/32)).val

structure Trace (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (win : Nat → Nat → Fin 32)
    (v : Fin ℓ.nctas → Stream) : Prop where
  inside : ∀ j m, m ≤ (v j).extra → Inside ℓ.grid ((v j).tile (ℓ := ℓ) j m)
  owner : ∀ {j b : Fin ℓ.nctas} {m n}, (ℓ.prog d).Started runs j.val → (ℓ.prog d).Started runs b.val →
    m ≤ (v j).extra → n ≤ (v b).extra →
    strip ℓ ((v j).tile (ℓ := ℓ) j m) = strip ℓ ((v b).tile (ℓ := ℓ) b n) → j = b ∧ m = n
  atStep : ∀ t n, n ≤ (runs t).length → ((tape t).st n).fault = false →
    ∀ {guard i srcs}, d.body[((tape t).st n).pc]? = some (guard,i) →
      guard.eval ((ℓ.prog d).env t) ((tape t).st n) = some true → sources i = some srcs →
      let m := stepAt tape win t n
      let ρ := valuation ℓ 262144 (ctx (ℓ := ℓ) t.1 (v t.1) m)
      ∃ zs ts, (∀ z ∈ zs, Term.eval ρ z = 0) ∧
        srcs.mapM (((tape t).st n).val ((ℓ.prog d).env t)) = some (ts.map (Term.eval ρ)) ∧
        assertion t.2.val (choice (ℓ := ℓ) win t) (tag (v t.1) m) ((tape t).st n).pc i zs ts ∧
        ∀ a, a < n → ((tape t).st a).pc = ((tape t).st n).pc →
          (spec t.2.val (choice (ℓ := ℓ) win t)).Observes ((ℓ.prog d).env t) ((tape t).st a) →
          stepAt tape win t a < m

set_option maxHeartbeats 800000 in
theorem trace (hd : decodeKernelText text = .ok d) (ha : ℓ.Admits d)
    (one : ℓ.block = (512,1,1)) (H : Contract ℓ d) (cert : Certificate d p)
    (checked : Checked d g)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (clean : ∀ t, ((tape t).st (runs t).length).fault = false)
    {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
    (journey : Journey g G name tape (fun t => (runs t).length) h win v) :
    Trace G tape win v := by
  obtain ⟨index,_,el,R,hist,path,_⟩ := journey
  obtain ⟨_,_,walk,_,_,_,_,box,_⟩ := identified hd
  obtain ⟨_,ok⟩ := prepared walk
  have inside := R.inside he hr.2.2 hist
  refine ⟨inside,fun old live a b eq =>
    R.exclusive he.upTo hr.2.2 hist H.grid.1 H.grid.2 old live a b (dec_inj H.positive.1 eq),?_⟩
  intro t n le live guard i srcs site on query
  let l := description.crew.memberAt (ℓ := ℓ) win t
  let w := spec t.2.val l.inp.elected
  obtain ⟨ha',hi⟩ := h.bounds t
  have test := cert.lanes l (Crew.member _ ha' hi _)
  change (spec (32*(t.2.val/32)+t.2.val%32) l.inp.elected).verified p l.inp
    (entry (32*(t.2.val/32)+t.2.val%32)) 2048 at test
  rw [Nat.div_add_mod] at test
  have scan := box.atLane (t := t) h hr tape el (w := l.inp.elected) rfl
  obtain ⟨ys,seg,_⟩ := (path.seen t) (Nat.zero_le _)
  rw [untilLive,ite_eq_right (by simp [clean t])] at seg
  have fact := Intervals.responding (w := w) (frame := entry t.2.val) h checked.ready ha ok.slots
    ok.names ok.clean ok.pairs cert.sync cert.code cert.ready hr he adm el R (hist t.1)
    scan ⟨_,seg⟩ (ctx (ℓ := ℓ) t.1 (v t.1)) (tag (v t.1)) rfl
    (fun m => by simp [w,spec,tag])
    (fun _ => rfl) (ok.start one t _ rfl)
    (fun i j x hi => by
      have large : 1024 ≤ x := of_decide_eq_true hi
      simp [valuation,not_lt.mpr large])
    (correct H (inside _)) (fun _ => rfl) (by
      intro i x y pair
      change some (Term.var 4,Term.var 5) = some _ at pair
      cases pair
      exact ⟨rfl,rfl⟩)
  exact fact.observed test le live site on query

#print axioms trace
end Lachesis.FA4Clc.Proof.Out
