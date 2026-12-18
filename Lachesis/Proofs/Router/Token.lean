import Proofs.Router.Thread
import Proofs.Router.Explore
import Proofs.Router.Sources
import Proofs.Router.Inputs
import Proofs.Router.Final

/-!
# Collecting the lanes of one token in a complete run

The meeting instances, the values read and the score stores all belong
to the same admitted execution. A score function is indexed by the
expert number. Only the first 256 entries are observed.
-/

namespace Lachesis.Router
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Fin ℓ.nctas} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

structure Token (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (c : Fin ℓ.nctas) where
  hc : Contract ℓ d
  hr : (ℓ.prog d).Runs runs
  he : (ℓ.prog d).Executes runs G
  ha : G.Admitted
  lane : Nat → Challenge ℓ d
  cta : ∀ i, (lane i).t.1 = c
  tid : ∀ i, i < 256 → (lane i).t.2.val = i
  tape : ∀ i, (lane i).rs = runs (lane i).t
  offers : ∀ i, i < 256 → (lane i).u = wire (ℓ := ℓ) runs c (i/32)
  sigmoid : Nat → Nat
  score : Nat → Nat
  words : ∀ i, Scored (lane i) (sigmoid i) (score i)
  routed : ∀ q : Fin 32, Routed (lane q)

theorem collect (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (done : (ℓ.prog d).Complete runs) (c : Fin ℓ.nctas) :
    Nonempty (Token (ℓ := ℓ) d runs G c) := by
  have a : Audit ℓ d runs runs G (fun _ => True) :=
    ⟨hd,hc.toLaunch,hr.1,fun _ => List.prefix_refl _,hr.later,hr.2.1,he,.inl ⟨ha,fun _ => trivial⟩⟩
  let atLane (i : Nat) : Fin ℓ.nctas × Fin ℓ.nthreads :=
    (c,⟨i%256,by rw [hc.nthreads]; omega⟩)
  choose lane ht hrun hu _ using fun i =>
    a.follow_complete done (atLane i) (fun y _ => (thread hc y).1.1)
  choose v s hv using fun i => (thread hc (lane i)).2.2.1
  have tid (i : Nat) (hi : i < 256) : (lane i).t.2.val = i := by
    rw [ht]; exact Nat.mod_eq_of_lt hi
  refine ⟨hc,hr,he,ha,lane,fun i => by rw [ht],tid,hrun,?_,v,s,hv,?_⟩
  · intro i hi
    rw [hu]
    change wire (ℓ := ℓ) runs c (i%256/32) = _
    rw [Nat.mod_eq_of_lt hi]
  · intro q
    exact (thread hc (lane q)).2.2.2 (by rw [tid _ (by omega)]; omega)

namespace Token
variable (b : Token (ℓ := ℓ) d runs G c)

include b in
theorem trace : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k :=
  fun t => (explored (b.lane 0).hd (b.lane 0).hc (fun y => (thread b.hc y).1)
    b.hr b.he b.ha t _ (b.hr.1 t).choose_spec).2.2

theorem lane_number (i : Nat) (hi : i < 256) :
    (b.lane i).env.lane.val = i%32 := by
  change (b.lane i).t.2.val%32 = _
  rw [b.tid i hi]

theorem zero (q : Fin 32) : (b.lane q).env.lane = q :=
  Fin.ext ((b.lane_number q (by omega)).trans (Nat.mod_eq_of_lt q.isLt))

theorem first (q : Fin 32) : (b.lane q).u = wire (ℓ := ℓ) runs c 0 := by
  rw [b.offers q (by omega),Nat.div_eq_of_lt q.isLt]

end Token

/-- An FP32 word actually published by a lane of this CTA. -/
def PublishedWord (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (c : Fin ℓ.nctas) (p v : Nat) : Prop :=
  v < 2^32 ∧ ∃ t, t.1 = c ∧ Stored (runs t) (runs t).length (sharedWord c p) v

/-- The logit, correction and actual pair of FP32 words at one expert. -/
def ExpertScore (ℓ : KLaunch) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (c : Fin ℓ.nctas) (i v s : Nat) : Prop :=
  PublishedWord (ℓ := ℓ) runs c i v ∧ PublishedWord (ℓ := ℓ) runs c (256+i) s ∧
  ∃ x b, x < 2^32 ∧ ℓ.Holds (ptr ℓ .logits + 4*(256*c.val+i)) 4 x ∧
    Correction ℓ (fun o k n => n < 2^(8*k) ∧ ℓ.Holds (ptr ℓ .bias + o) k n) i b ∧ Score x b v s

namespace Token

variable (b : Token (ℓ := ℓ) d runs G c) {i p v : Nat}

theorem read (hr : SharedRead (b.lane i) p v) {s : Nat}
    (hs : PublishedWord (ℓ := ℓ) runs c p s) : v = s := by
  obtain ⟨j,w,h,hl⟩ := hr
  obtain ⟨hw,t,_,hst⟩ := hs
  rw [b.tape,b.cta] at h
  have he := hst.value (b.lane i).hd (b.lane i).hc b.hr b.he b.ha b.trace h
    (by rw [sharedWord_length]; exact hw)
  rw [he] at hl
  exact Eq.trans hl (Nat.mod_eq_of_lt hw)

theorem scores (hi : i < 256) : ExpertScore ℓ runs c i (b.sigmoid i) (b.score i) := by
  obtain ⟨⟨x,bias,hx,hb,hs⟩,hv,hsc,⟨hvl,hsl⟩,_⟩ := b.words i
  obtain ⟨hx',hh⟩ := hx.value b.hr b.he b.ha b.trace (b.tape i)
  have hb' := hb.value b.hr b.he b.ha b.trace (b.tape i)
  rw [b.tape,b.cta,b.tid i hi] at hv hsc
  rw [b.cta,b.tid i hi] at hh
  rw [b.tid i hi] at hb'
  exact ⟨⟨hvl,_,b.cta i,hv⟩,⟨hsl,_,b.cta i,hsc⟩,x,bias,hx',hh,hb',hs⟩

end Token

#print axioms collect
#print axioms Token.scores

end Lachesis.Router
