import Proofs.FA4.Output.Soft.Probability

/-!
# The interval after the late P hand-off

A parity wait starts the straight row reduction. The labelled wait and the
tile's final statistics barrier bound this interval on every complete path,
independently of the preceding election.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)
open Lachesis.FA4.Matrix (Block Soft)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {x : ThreadTape d runs t}
  {i w : Nat} {inspect : Cut.Inspection} {rows : List Cut.Row}

/-- Before a tile, the maximum and sum have their reduction identities.
The repeated block reads its two inputs from the tape. -/
def Entry (b : Block ℓ c) (x : ThreadTape d runs t) (i old prevSum : Nat) : Prop :=
  if b.z = 0 then old = 0xff800000 ∧ prevSum = 0
  else (x.st i).regs 2458 = some old ∧ (x.st i).regs 2456 = some prevSum

def waitPC (p : Bool) := if p then 2397 else 3309
def length (p : Bool) := (if p then 2527 else 3443) - waitPC p

def reduction (d : KDecoded) (p : Bool) : List Line :=
  (d.body.drop (waitPC p)).take (length p)

structure Window (b : Block ℓ c) (f : Profile ℓ runs) (x : ThreadTape d runs t) (w : Nat) : Prop where
  pos : f.pos t w = b.atKey (waitPC (b.z == 0))
  live : w + length (b.z == 0) < (runs t).length
  pc : ∀ k ≤ length (b.z == 0), (x.st (w+k)).pc = waitPC (b.z == 0)+k
  path : Origin.Segment x w (reduction d (b.z == 0))

structure Exit (b : Block ℓ c) (f : Profile ℓ runs) (x : ThreadTape d runs t)
    (w m factor sum : Nat) : Prop where
  window : Window b f x w
  max : (x.st (w+length (b.z == 0))).regs 1588 = some m
  mul : b.z ≠ 0 → (x.st (w+length (b.z == 0))).regs 2853 = some factor
  total : (x.st (w+length (b.z == 0))).regs 2456 = some sum

private theorem rowPrior (tr : Protocol.Trace d f) (hb : Soft b t) :
    f.Prior d t (b.atKey (waitPC (b.z == 0))) ∧ f.Prior d t (b.tail 3451) := by
  have hg : t.2.val < 256 := by have := hb.group; have := b.hg; omega
  have ht : b.tile+1 ≤ passes ℓ c := b.ht
  have hz := b.hz
  have h : Protocol.Label f t (b.atKey (waitPC (b.z == 0)))
      (.wait (192+8*(t.2.val/128)) (b.tile*(keys ℓ+1)+b.z+1)) := by
    by_cases he : b.z = 0 <;>
      simp [Protocol.Label,siteAt,hb.cta,Block.atKey,waitPC,ht,Site.tile,hg,Site.stage,he,hz,
        Nat.pos_of_ne_zero,Site.softmax]
  have h' : Protocol.Label f t (b.tail 3451)
      (.bar (3+t.2.val/32) 64 false (b.tile*(keys ℓ+1)+keys ℓ) (t.2.val%32)) := by
    simp [Protocol.Label,siteAt,hb.cta,Block.tail,ht,Site.tile,hg,Site.stage,Site.softmax]
  exact ⟨tr.prior h.role,tr.prior h'.role⟩

private theorem straightRow (hd : decodeKernelText text = .ok d) (p : Bool) :
    Tape.straight d.body (waitPC p) (length p) := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      [false,true].all fun p => Tape.straight d.body (waitPC p) (length p)) = some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

theorem window (hd : decodeKernelText text = .ok d) (hp : Cut.Page inspect f x rows)
    (he : Cut.Exits d runs t) (hb : Soft b t) (tr : Protocol.Trace d f) :
    ∃ w, Window b f x w := by
  obtain ⟨v,hv,hex⟩ := he
  obtain ⟨ha,hz⟩ := rowPrior tr hb
  obtain ⟨w,hw,hwa⟩ := ha.exit hv hex
  obtain ⟨j,hj,hja⟩ := hz.exit hv hex
  have hwj : w < j := by
    apply (f.lt hw hj).mp
    rw [hwa,hja]
    exact .inr ⟨rfl,.inl b.hz⟩
  have hpc : (x.st w).pc = waitPC (b.z == 0) := by rw [location hp hw,hwa]; rfl
  have hpc' : (x.st j).pc = 3451 := by rw [location hp hj,hja]; rfl
  obtain ⟨hle,hpc,hpath⟩ := x.span (straightRow hd (b.z == 0)) hwj hj hpc (by
    rw [hpc']
    cases (b.z == 0) <;> simp [waitPC,length] <;> omega)
  exact ⟨w,hwa,lt_of_le_of_lt hle hj,hpc,hpath⟩

theorem Window.lt (hw : Window b f x w) : w < (runs t).length :=
  lt_of_le_of_lt (Nat.le_add_right _ _) hw.live

/-- An untouched register between the two straight segments of the
same visit is unchanged even when an election branches in between. -/
theorem preserve {tile z start span wait len : Nat}
    (loc : ∀ {j}, j < (runs t).length → (x.st j).pc = (f.pos t j).pc)
    (before : i + span < (runs t).length)
    (pos : ∀ k ≤ span, f.pos t (i+k) = ⟨tile,z,start+k⟩)
    (live : w + len < (runs t).length)
    (waitPos : f.pos t w = ⟨tile,z,wait⟩)
    (pc : ∀ k ≤ len, (x.st (w+k)).pc = wait+k)
    (sep : start+span < wait)
    {k m : Nat} {ds : List Nat} (hk : k ≤ span) (hm : m ≤ len)
    (hc : Tape.untouched d.body (start+k) (wait+m) ds) :
    ∀ r ∈ ds, (x.st (w+m)).regs r = (x.st (i+k)).regs r := by
  have hl : start+k < wait := by omega
  have hw : w < (runs t).length := by omega
  have hi := lt_of_le_of_lt (Nat.add_le_add_left hk _) before
  have hpos := pos k hk
  have hiw : i+k < w := by
    apply (f.lt hi hw).mp
    rw [hpos,waitPos]
    exact .inr ⟨rfl,.inr ⟨rfl,hl⟩⟩
  apply x.keeps hc (by omega) (lt_of_le_of_lt (Nat.add_le_add_left hm _) live)
  intro j hj hjm
  rcases Nat.lt_or_ge j w with hlt|hle
  case inr =>
    have he := pc (j-w) (by omega)
    rw [Nat.add_sub_of_le hle] at he
    omega
  have hj' := lt_trans hlt hw
  rw [loc hj']
  rcases hj.eq_or_lt with rfl | hj
  · rw [hpos]
    exact ⟨le_rfl,lt_of_lt_of_le hl (Nat.le_add_right _ _)⟩
  have hlo := f.mono hj' hj
  have hhi := f.mono hw hlt
  rw [hpos] at hlo
  rw [waitPos] at hhi
  change Point.Lt _ _ at hlo hhi
  simp only [Point.Lt] at hlo hhi
  omega

end Lachesis.FA4.Out.Softmax
