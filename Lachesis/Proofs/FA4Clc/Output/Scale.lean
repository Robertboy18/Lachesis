import Proofs.FA4Clc.Output.Back
import Proofs.FA4Clc.Output.Exchange
import Proofs.FA4.Output.Correction.Carry

/-!
# Publication of the rescale factor

The ballot follows one or two instructions after the statistics
load and comparison, depending on which half is being corrected.
Both halves use the scalar selected in the current softmax visit.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {j i k h a : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t} {s r : FA4.Out.Row} {H : TileRun w f tape G}
  {R : AtRow w b.tile i h a} {u : Thread ℓ}

open FA4.Out.Softmax.Graph (factor)
open FA4.Matrix (LaneOp)

namespace Scale

def layout (g : Nat) : FA4.Out.Rescale.Layout :=
  ⟨5401+230*g,4-g,fun op j => match op with
    | .rescaleSt => 5416+230*g+26*(j+1)
    | _ => 5416+230*g+26*j+(if j = 0 then 0 else 1)⟩

private def sent (d : KDecoded) (s : Stage) :=
  let k := s.start+(factor s.spec+1)
  let r := s.spec.factor
  Tape.untouched d.body k (k+4) [r] &&
    (d.body[k+4]?.any fun line => match line with
      | (none,.st .weak (.sp .shared) 4 _ [.reg y]) => y == r
      | _ => false)

private def check (d : KDecoded) :=
  ([Stage.masked,Stage.plain].all (sent d)) && (List.range 2).all fun g =>
    FA4.Out.Rescale.check d (layout g) &&
      (d.body[(layout g).start]?.any fun line => match line with
        | (none,.ld .weak (.sp .shared) 4 [_] _) => true
        | _ => false)

private theorem checked (hd : decodeKernelText text = .ok d) : check d := by
  have h : (decodeKernelText text).toOption.map check = some true := by native_decide
  exact FA4.of_decode h hd

theorem at_load {g : Nat} (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    FA4.Out.Rescale.check d (layout g) ∧ ∃ dst addr,
      d.body[(layout g).start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked hd)).2 g (List.mem_range.mpr hg)
  simp only [Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨hc,_,hl,h⟩ := h
  refine ⟨hc,?_⟩
  split at h
  · exact ⟨_,_,hl⟩
  exact (Bool.false_ne_true h).elim

theorem at_store {s : Stage} (hd : decodeKernelText text = .ok d) (hs : s.first = false) :
    let k := s.start+(factor s.spec+1)
    Tape.untouched d.body k (k+4) [s.spec.factor] ∧ ∃ addr,
      d.body[k+4]? = some (none,.st .weak (.sp .shared) 4 addr [.reg s.spec.factor]) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked hd)).1 s
    (by cases s <;> first | decide | exact (Bool.false_ne_true hs.symm).elim)
  simp only [sent,Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨hc,_,hl,h⟩ := h
  refine ⟨hc,?_⟩
  split at h
  · rw [hl]
    simp [beq_iff_eq.mp h]
  exact (Bool.false_ne_true h).elim

end Scale

theorem Iteration.factor_read {hz : b.z+1 < 1+w.extra b.tile}
    (A : Iteration H (b.next hz) t R s) (ha : s.factor < 2^32)
    (cu : Matrix.Correction w u) (hu : u.2.val = 256+t.2.val%128) :
    ∃ j dst addr, j < (runs u).length ∧ f.pos u j = b.afterKey (Scale.layout b.g).start ∧
      d.body[(Scale.layout b.g).start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) ∧
      ((tape u).st (j+1)).regs dst = some s.factor := by
  let c : Stats.Cell w := ⟨b.tile,b.z,t.2,false,Nat.le_of_lt_succ b.ht,
    by omega,by simp,A.soft.low⟩
  have send : c.Uses t true := ⟨A.soft.home,rfl⟩
  have recv : c.Uses u false := ⟨cu.home,hu⟩
  have g : t.2.val/128 = b.g := A.soft.group
  obtain ⟨m,l,B⟩ := A.registers
  have V := B.visit
  let st := (b.next hz).stage
  have he : st.first = false := by simp [st,Block.first,Block.next]
  let k := factor st.spec + 1
  have width : k+4 ≤ st.span := by unfold k; cases st <;> decide
  have pos : (b.next hz).atKey (st.start+(k+4)) = c.point true := by
    by_cases small : b.z+1 ≤ w.masks b.tile <;>
      simp [c,Stats.Cell.point,Block.atKey,k,st,Block.stage,Block.next,small,hz.ne] <;> rfl
  have h₁ := V.atPos k (show k ≤ st.span by omega)
  have h₂ := V.atPos (k+4) width
  have live : m+(k+4) < (runs t).length :=
    lt_of_le_of_lt (Nat.add_le_add_left width m) V.before
  obtain ⟨keep,addr,line⟩ := Scale.at_store H.decode he
  rw [Nat.add_assoc] at keep line
  have eq := Profile.keeps (x:=tape t) (f:=f) (fun hk => H.pc hk rfl)
    (show m+k < (runs t).length by omega) live h₁ h₂ (by omega) keep st.spec.factor (by simp)
  have hs := B.factor (Nat.succ_ne_zero _)
  rw [Nat.add_assoc] at hs
  obtain ⟨j,hj,hp⟩ := H.reached cu.home (H.stats.prior recv)
  have ld : c.point false = b.afterKey (Scale.layout b.g).start := by
    simp [c,Stats.Cell.point,Block.afterKey,Scale.layout,hz.ne,g]
  obtain ⟨-,dst,src,hl⟩ := Scale.at_load H.decode b.hg
  refine ⟨j,dst,src,hj,hp.trans ld,hl,?_⟩
  apply (H.channel send recv).receive H.matrix.events H.matrix.admitted live (h₂.trans pos)
    (x:=tape t) (addr:=addr) _ (eq.trans hs) ha hj hp (addr':=src)
  · rw [H.pc hj hp,ld]
    exact hl
  rw [H.pc live h₂]
  exact line

#print axioms Iteration.factor_read
end Lachesis.FA4Clc.Proof
