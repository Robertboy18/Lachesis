import Proofs.Kit.Flow.Rewrite
import Proofs.Kit.Flow.Return
import Proofs.Kit.Annot
import Proofs.Kit.Lines

/-!
# Checking a segment with scalar memory accesses

A caller supplies the transfers along a path, including symbolic addresses
and any known load results. The checker matches them in order, checking
the intervening computations and branches with Flow's register bank.
A transfer obligation refers to the model's bytes and record. It must
establish progress even before the access has executed. A load result
need only hold for records in the run being analyzed.

`Flow.walk` supplies the path and the bank at the cut. The scalar client
uses the call index to match its transfers in order, and checks that the
walk consumed them all. The transfer proofs justify the effects and
progress on every prefix, including one ending just before a transfer.
-/

namespace Lachesis.Flow

/-- Runs from this state with records satisfying P have length at most n,
emit only Q records, and can step again unless they have exited. -/
def BoundedFrom {L : Type} (e : Env Nat L) (P Q : StepOut L → Prop) (n : Nat) (s : State) : Prop :=
  RunBound e (fun rs => ∀ r ∈ rs, P r) n s fun rs z =>
    (∀ r ∈ rs, Q r) ∧ (Exited e z ∨ ∃ r z', Valid e z r z')

variable {L : Type} {e : Env Nat L} {P Q : StepOut L → Prop} {n m : Nat} {s : State}

theorem BoundedFrom.mono (h : BoundedFrom e P Q n s) (hle : n ≤ m) : BoundedFrom e P Q m s := by
  intro rs z hr hp
  obtain ⟨hb,hq⟩ := h hr hp
  exact ⟨hb.trans hle,hq⟩

theorem BoundedFrom.step (h : ∃ r z, Valid e s r z)
    (post : ∀ r z, Valid e s r z → P r → Q r ∧ BoundedFrom e P Q n z) :
    BoundedFrom e P Q (n+1) s := by
  rintro (_|⟨r,rs⟩) z hr hp
  · change z = s at hr
    subst z
    exact ⟨Nat.zero_le _,by simp,.inr h⟩
  obtain ⟨u,hv,hr⟩ := hr
  obtain ⟨h1,h2⟩ := post r u hv (hp r (.head _))
  obtain ⟨hb,hq,hend⟩ := h2 hr (fun _ hm => hp _ (.tail _ hm))
  exact ⟨Nat.succ_le_succ hb, List.forall_mem_cons.mpr ⟨h1,hq⟩, hend⟩

theorem BoundedFrom.exit (hc : e.code[s.pc]? = some (none,.exit)) (hf : s.fault = false)
    (hq : Q ⟨[[.exit]],[]⟩) : BoundedFrom e P Q 1 s := by
  apply BoundedFrom.step (n := 0) (Can.valid hc rfl hf ⟨(),_,_,rfl⟩)
  intro r z hv _
  obtain ⟨rfl,rfl⟩ := valid_exit hc hv
  refine ⟨hq,?_⟩
  intro rs u hr _
  have he : Exited e {s with pc := e.code.length} := List.getElem?_eq_none (le_refl _)
  obtain ⟨rfl,rfl⟩ := run_exited hr he
  exact ⟨le_rfl,by simp,.inl he⟩

namespace Segment

private def config (reduce : Term → Term) (w : Nat) (ts : List Transfer) : Config where
  window := w
  reduce := reduce
  reply := fun _ cursor call => ts[cursor]?.bind fun t => t.reply call

/-- Verify that the walk consumes exactly the supplied transfers and reaches the cut. -/
def check (code : Array Line) (reduce : Term → Term) (w stop : Nat) (cut : Nat → Bank → Bool)
    (fuel pc : Nat) (b : Bank) (ts : List Transfer) : Bool :=
  (walk (config reduce w ts) code stop fuel pc b).any fun p =>
    p.log.countP (fun x => x.2.isSome) == ts.length && cut p.next p.bank

variable {reduce : Term → Term} {ts : List Transfer} {cut : Nat → Bank → Bool} {stop : Nat}

private theorem sound_walk {fuel cursor : Nat} {b : Bank} {p : Path}
    (h : walk (config reduce e.window ts) e.code.toArray stop fuel s.pc b cursor = some p)
    (hit : cut p.next p.bank)
    (hs : Sound ρ reduce) (hb : Holds ρ b s) (hf : s.fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ t ∈ ts, t.Ok e ρ P Q)
    (post : ∀ z b', cut z.pc b' → z.fault = false → Holds ρ b' z → BoundedFrom e P Q n z) :
    BoundedFrom e P Q (fuel+n) s := by
  induction fuel generalizing s b cursor p with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',⟨g,i⟩,m,hk,hcode,hm,hpath⟩ := walk_cases h
    cases Nat.succ.inj hk
    simp only [List.getElem?_toArray] at hcode
    simp only [List.size_toArray] at hm
    have hdir : Directed e s (config reduce e.window ts) := by
      intro a ha
      contradiction
    have hstep : (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
        Q r ∧ z.pc = m.next ∧ z.fault = false ∧ Holds ρ m.bank z := by
      rcases move_ok rfl hs hb hf hcode hdir hm with
        ⟨_,can,after⟩ | ⟨c,ds,vs,_,hfire,ha,hr,hnext,hbank⟩
      · refine ⟨can,?_⟩
        intro r z hr _
        obtain ⟨rfl,hpc,hf',hb'⟩ := after r z hr
        exact ⟨h0,hpc,hf',hb'⟩
      · obtain ⟨t,hts,hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨can,after⟩ := Transfer.effect (ht t (List.mem_of_getElem? hts)) hr ha hf hfire
        refine ⟨can,?_⟩
        intro r z hv hp
        obtain ⟨hq,hpc,hf',hres⟩ := after r z hv hp
        exact ⟨hq,hpc.trans hnext.symm,hf',hbank ▸ hres _ hb⟩
    rw [Nat.succ_add]
    apply BoundedFrom.step hstep.1
    intro r z hv hp
    obtain ⟨hq,hpc,hf',hb'⟩ := hstep.2 r z hv hp
    refine ⟨hq,?_⟩
    rcases hpath with ⟨_,_,q,hq,rfl⟩ | ⟨_,rfl⟩
    · rw [← hpc] at hq
      exact ih hq hit hb' hf'
    · exact (post z m.bank (by simpa only [hpc] using hit) hf' hb').mono (Nat.le_add_left _ _)

/-- Discharge a segment by proving the transfers and its continuation. -/
theorem sound {fuel : Nat} {b : Bank}
    (h : check e.code.toArray reduce e.window stop cut fuel s.pc b ts)
    (hs : Sound ρ reduce) (hb : Holds ρ b s) (hf : s.fault = false)
    (h0 : Q ⟨[],[]⟩) (ht : ∀ t ∈ ts, t.Ok e ρ P Q)
    (post : ∀ z b', cut z.pc b' → z.fault = false → Holds ρ b' z → BoundedFrom e P Q n z) :
    BoundedFrom e P Q (fuel+n) s := by
  simp only [check, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨_,hw,_,hit⟩ := h
  exact sound_walk hw hit hs hb hf h0 ht post

end Segment
end Lachesis.Flow
