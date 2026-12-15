import Proofs.FA4.Warp.ProgressPoints
import Proofs.Kit.Warp.Ballot

/-! # The optional correction paths

The decision is uniform at each dynamic ballot. Thus if any lane reaches
a rescaling operation, all peers must also take that route to pass it.
-/

namespace Lachesis.FA4.ProgressPoints

open Lachesis.Front Lachesis.Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t u : Thread ℓ} {p q : Point}

private def stop (p : Point) : Nat := if p.pc < 3784 then 3784 else 4013

private theorem ballots (hd : decodeKernelText text = .ok d) (p : Point) :
    ballotJump d.body (voteP p).pc (stop p) := by
  have hb : (decodeKernelText text).toOption.map (fun d =>
      ballotJump d.body 3565 3784 && ballotJump d.body 3790 4013) = some true := by native_decide
  rw [hd] at hb
  have hh : ballotJump d.body 3565 3784 ∧ ballotJump d.body 3790 4013 := by
    simpa only [Bool.and_eq_true] using Option.some.inj hb
  unfold voteP stop
  split
  · exact hh.1
  · exact hh.2

private theorem start (ho : optional p.pc) :
    (voteP p).pc + 3 ≤ p.pc ∧ p.pc < stop p := by
  unfold optional at ho
  unfold voteP stop
  split <;> dsimp only <;> omega

private theorem lt_vote (ho : optional p.pc) : voteP p < p :=
  .inr ⟨rfl,.inr ⟨rfl,by have := (start ho).1; omega⟩⟩

private theorem mandatory (hd : decodeKernelText text = .ok d) (p : Point) :
    Meeting d (voteP p).pc ∧ ¬optional (voteP p).pc := by
  refine ⟨ballot_meets (ballots hd p),?_⟩
  unfold voteP optional
  split <;> dsimp only <;> decide

private def Past (d : KDecoded) (f : Profile ℓ runs) (t : Thread ℓ) (p : Point) : Prop :=
  (∃ i, i < (runs t).length ∧ (p = f.pos t i ∨ p < f.pos t i)) ∨
  (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s)

private theorem Past.reach (hr : Past d f t p) (hp : f.Prior d t p) : f.reached t p := by
  rcases hr with ⟨i,hi,he | he⟩ | ⟨s,hx,hs⟩
  · exact ⟨i,hi,he.symm⟩
  · obtain ⟨j,hj,ha⟩ := hp.prior hi he
    exact ⟨j,lt_trans hj hi,ha⟩
  · exact hp.exit hx hs

private theorem Past.before (hr : Past d f t p) (hlt : q < p) : Past d f t q := by
  apply hr.imp_left
  rintro ⟨i,hi,h⟩
  exact ⟨i,hi,.inr (h.elim (fun he => he ▸ hlt) (Point.trans hlt))⟩

private theorem Past.of_reached (hr : f.reached t p) : Past d f t p := by
  obtain ⟨i,hi,he⟩ := hr
  exact .inl ⟨i,hi,.inl he.symm⟩

private theorem path (h : ProgressPoints d f) (hd : decodeKernelText text = .ok d)
    (ho : optional p.pc) (hp : Past d f t p) (hv : f.Prior d t (voteP p)) :
    ∃ i m o ins, f.pos t i = voteP p ∧
      (∃ k j, ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins)) ∧
      i+3 < (runs t).length ∧ f.pos t (i+2) < p ∧
      f.pos t (i+3) = {p with pc := if votePred ins = 0 then (voteP p).pc+3 else stop p} := by
  obtain ⟨x,hx,hex⟩ := h.tapes t
  obtain ⟨i,hi,hi'⟩ := (hp.before (lt_vote ho)).reach hv
  have same (j : Nat) (hj : j ≤ 3) (hl : i+j < (runs t).length)
      (he : ∀ k < j, (x.st (i+k)).pc = (voteP p).pc+k) :
      (f.pos t (i+j)).outer = p.outer ∧ (f.pos t (i+j)).inner = p.inner := by
    induction j with
    | zero => rw [Nat.add_zero,hi']; exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨ho',hi''⟩ := ih (by omega) (by omega) (fun k hk => he k (by omega))
      have hpc := he j (by omega)
      rw [hx (by omega)] at hpc
      obtain ⟨ho'',hi'''⟩ := h.straight (i := i+j) hl (by
        rw [hpc]
        unfold voteP; split <;> dsimp only <;> omega)
      exact ⟨ho''.trans ho',hi'''.trans hi''⟩
  have small (j : Nat) (hj : j < 3) (hl : i+j < (runs t).length)
      (he : ∀ k ≤ j, (x.st (i+k)).pc = (voteP p).pc+k) : f.pos t (i+j) < p := by
    obtain ⟨ho',hi''⟩ := same j (by omega) hl (fun k hk => he k (by omega))
    exact .inr ⟨ho',.inr ⟨hi'',by rw [← hx hl,he j le_rfl]; have := (start ho).1; omega⟩⟩
  have hn : ∀ j : Nat, j < 3 → i+j < (runs t).length →
      (∀ k ≤ j, (x.st (i+k)).pc = (voteP p).pc+k) →
      i+j+1 < (runs t).length ∨ Exited ((ℓ.prog d).env t) (x.st (runs t).length) := by
    intro j hj hl he
    have hs := small j hj hl he
    rcases hp with ⟨l,hll,hle⟩ | hp
    · have hlt := (f.lt hl hll).mp (hle.elim (fun e => e ▸ hs) (Point.trans hs))
      exact .inl (by omega)
    · exact .inr (hex hp)
  have h0 := (hx hi).trans (congrArg Point.pc hi')
  obtain ⟨hl,h1,h2,r,o,ins,hr,⟨k,j,hm⟩,h3⟩ := ballot_next x (ballots hd p) hi h0 hn
  have he : ∀ k ≤ 2, (x.st (i+k)).pc = (voteP p).pc+k := by
    intro k hk
    interval_cases k
    exact h0
    exact h1
    exact h2
  obtain ⟨ha,hb⟩ := same 3 le_rfl hl (fun k hk => he k (by omega))
  refine ⟨i,_,o,ins,hi',⟨k,j,by simpa [ownAt,hr,env_meet] using hm⟩,hl,small 2 (by decide) (by omega) he,?_⟩
  rw [hx hl] at h3
  generalize f.pos t (i+3) = z at *
  cases z
  simp only [Point.mk.injEq]
  exact ⟨ha,hb,h3⟩

private theorem optional_reach (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hp : f.reached t p) (ho : optional p.pc) (hu : u.1 = t.1)
    (hw : u.2.val/32 = t.2.val/32) (hup : Past d f u p) : f.reached u p := by
  obtain ⟨i,m,o,ins,hi,⟨k,j,hm⟩,hl,hs,hn⟩ := h.path hd ho (.of_reached hp) (h.ballot hp ho)
  have htest : votePred ins = 0 := by
    by_contra hbad
    rw [ite_eq_right hbad] at hn
    have hg : p < f.pos t (i+3) := by rw [hn]; exact .inr ⟨rfl,.inr ⟨rfl,(start ho).2⟩⟩
    obtain ⟨i',hi',rfl⟩ := hp
    have := (f.lt (by omega) hi').mp hs
    have := (f.lt hi' hl).mp hg
    omega
  have hV := mandatory hd p
  have hv := h.prior (t := t) ⟨i,by omega,hi⟩ hV.1 hV.2 hu hw
  obtain ⟨i',m',o',ins',hi',⟨k',j',hm'⟩,hl',_,hn'⟩ := h.path hd ho hup hv
  rw [hu,hw] at hm'
  have hsame := (h.required hd).word hd hc hr hP (visit hm) (visit hm') (hi.symm ▸ hV) (hi.trans hi'.symm)
  subst m'
  have he := met_eq hr.2.1 (meetIn_of_ownAt hm) (meetIn_of_ownAt hm')
  rw [← he, ite_eq_left htest] at hn'
  apply hup.reach
  apply h.inside ⟨i'+3,hl',hn'⟩ _ ho
  · unfold voteP
    split <;> rfl
  · unfold voteP
    split <;> dsimp only <;> decide

/-- Every reached rendezvous is obligatory also for peers that have taken
the correction warp's other branch in a different iteration. -/
theorem meetings (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) : WarpPoints d f (Meeting d) := by
  refine ⟨h.sites,?_,?_⟩
  · intro t i hi hm
    obtain ⟨_,hv⟩ := (h.mark hd hi).mp hm
    exact ⟨_,hv⟩
  intro t u p hp hm hu hw
  by_cases ho : optional p.pc
  · have hh := h.optional_reach hd hc hr hP hp ho hu hw
    constructor
    · intro i hi hlt
      obtain ⟨j,hj,rfl⟩ := hh (.inl ⟨i,hi,.inr hlt⟩)
      exact ⟨j,(f.lt hj hi).mp hlt,rfl⟩
    · intro s hs he
      exact hh (.inr ⟨s,hs,he⟩)
  · exact h.prior hp hm ho hu hw

end Lachesis.FA4.ProgressPoints
