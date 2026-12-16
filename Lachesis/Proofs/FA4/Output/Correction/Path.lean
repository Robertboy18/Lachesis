import Proofs.FA4.Output.Interval
import Proofs.FA4.Output.Correction.Branch

/-!
# The dynamic correction interval

The matching factor read and release lie in one key iteration. In
between, only the ballot branch can change control flow. In its skipped
case there is no visit to an intermediate store. Otherwise the arithmetic
and tensor operations form one register segment from the original load.
-/

namespace Lachesis.FA4.Out.Rescale

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {i j k c dst a : Nat} {u : Thread ℓ} {b : Block ℓ c} {op : LaneOp}
  {x : ThreadTape d runs u} {addr : Src Reg} {inspect : Cut.Inspection} {rows : List Cut.Row}

theorem path {s : Layout} {outer inner : Nat} {site : LaneOp → Nat → Point}
    (run : (ℓ.prog d).Runs runs) (hc : check d s)
    (exit : Exited ((ℓ.prog d).env u) (x.st (runs u).length))
    (loc : ∀ {k}, k < (runs u).length → (x.st k).pc = (f.pos u k).pc)
    (atSite : ∀ op, op = .rescaleLd ∨ op = .rescaleSt → ∀ k, site op k = ⟨outer,inner,s.pc op k⟩)
    (hi : i < (runs u).length) (hpos : f.pos u i = ⟨outer,inner,s.start⟩)
    (endAt : f.reached u ⟨outer,inner,s.target+1⟩)
    (hl : d.body[s.start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (x.st (i+1)).regs dst = some a)
    (hw : a < 2^32) (hf : (f32.ex false a).fin = true) (hu : val f32 a ≤ 1) :
    (a = 0x3f800000 ∧ ∀ k < 8, ¬f.reached u (site .rescaleSt k)) ∨
    Origin.Segment x i (s.code d) ∧
      ∀ op, op = .rescaleLd ∨ op = .rescaleSt → ∀ k < 8,
        i+s.offset op k < (runs u).length ∧ f.pos u (i+s.offset op k) = site op k := by
  obtain ⟨j,hj,he⟩ := endAt
  have hij : i < j := by
    apply (f.lt hi hj).mp
    rw [hpos,he]
    exact .inr ⟨rfl,.inr ⟨rfl,by simp [Layout.target]; omega⟩⟩
  have wide := (decision hc hl).2.1
  obtain ⟨h₅,hpre,choice⟩ := branch run hc exit hij hj
    (by rw [loc hi,hpos]) (by rw [loc hj,he]) hl hs hw hf hu
  rcases choice with ⟨ha,skip⟩|⟨taken,straight⟩
  · left
    refine ⟨ha,?_⟩
    rintro k hk ⟨v,hv,pv⟩
    obtain ⟨lo,lt,eq⟩ := slot hc (.inr rfl) hk
    rw [atSite _ (.inr rfl),eq] at pv
    have hv' : i < v := by
      apply (f.lt hi hv).mp
      rw [hpos,pv]
      exact .inr ⟨rfl,.inr ⟨rfl,by dsimp; omega⟩⟩
    have hv'' : v < i+(s.vote+3) := by
      apply (f.lt hv (lt_of_le_of_lt h₅ hj)).mp
      rw [pv,Profile.between (x:=x) loc hj hpos he (by omega) h₅,skip]
      exact .inr ⟨rfl,.inr ⟨rfl,by simp [Layout.target]; omega⟩⟩
    have hp' := hpre (v-i) (by omega)
    rw [Nat.add_sub_of_le hv'.le,loc hv,pv] at hp'
    dsimp only at hp'
    omega
  right
  have hx : i+(s.vote+3) < j := h₅.lt_of_ne (by
    intro e
    rw [e,loc hj,he] at taken
    simp only [Layout.target] at taken
    omega)
  obtain ⟨hle,hpc,-⟩ := x.span straight hx hj taken
    (fun k hk => by rw [loc hj,he]; simp only [Layout.target]; omega)
  have atPc (k : Nat) (hk : k ≤ s.width) : (x.st (i+k)).pc = s.start + k := by
    rcases lt_or_ge k (s.vote+3) with h|h
    · exact hpre k h
    have eq := hpc (k-(s.vote+3)) (by omega)
    rw [Nat.add_assoc,Nat.add_sub_of_le h,Nat.add_assoc,Nat.add_sub_of_le h] at eq
    exact eq
  refine ⟨⟨x.live_of_lt ?_,?_⟩,?_⟩
  · have := List.length_take_le s.width (d.body.drop s.start)
    unfold Layout.code
    omega
  · intro k z hz
    have hk := (List.getElem?_eq_some_iff.mp hz).1
    simp only [Layout.code,List.length_take] at hk
    rw [atPc k (by omega)]
    rwa [Layout.code,List.getElem?_take_of_lt (by omega : k < s.width),List.getElem?_drop] at hz
  · intro op ho k hk
    obtain ⟨-,hlt,eq⟩ := slot hc ho hk
    exact ⟨by omega,by rw [Profile.between (x:=x) loc hj hpos he (by omega) (by omega),
      atPc _ hlt.le,atSite _ ho,eq]⟩

#print axioms path
end Lachesis.FA4.Out.Rescale
