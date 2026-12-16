import Proofs.FA4Clc.Output.Stream

/-!
# The final exchange at the end of this tile

The sum and maximum occupy adjacent steps, in different shared
arrays. The correction lane receives both words of the same final
iteration, even with a nonpositive count of key blocks.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t} {s : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a}
  {u : Thread ℓ} {e : Nat}

open FA4.Out.Online (Stream)
open Lachesis.Float (bf16)
open FA4.Out (κ)

namespace Tail

def start (g : Nat) := 5865+353*g
def dst (g : Nat) := 6665+468*g

/-- Discharge a tape check on each of the two half-tiles and
each case of a binary choice in its epilogue. -/
theorem halves (hd : decodeKernelText text = .ok d) {g : Nat} (hg : g < 2) (z : Bool)
    (test : KDecoded → Nat → Bool → Bool)
    (h : (decodeKernelText text).toOption.map (fun d =>
      (List.range 2).all fun g => [false,true].all (test d g)) = some true) :
    test d g z := by
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (FA4.of_decode h hd) g (List.mem_range.mpr hg)) z (by cases z <;> simp)

private def check (d : KDecoded) (g : Nat) (extra : Bool) :=
  let reg := if extra then 1870 else 2746
  let k := 5209+extra.toNat
  Tape.untouched d.body 5203 k [reg] &&
  (d.body[k]?.any fun line => match line with
    | (none,.st .weak (.sp .shared) 4 _ [.reg y]) => y == reg
    | _ => false) &&
  (d.body[start g+extra.toNat]?.any fun line => match line with
    | (none,.ld .weak (.sp .shared) 4 [y] _) => y == dst g + extra.toNat
    | _ => false)

private theorem checked (hd : decodeKernelText text = .ok d) {g : Nat} (hg : g < 2) (extra : Bool) :
    let reg := if extra then 1870 else 2746
    let k := 5209+extra.toNat
    Tape.untouched d.body 5203 k [reg] ∧
    (∃ addr, d.body[k]? = some (none,.st .weak (.sp .shared) 4 addr [.reg reg])) ∧
    (∃ addr, d.body[start g+extra.toNat]? =
      some (none,.ld .weak (.sp .shared) 4 [dst g+extra.toNat] addr)) := by
  have h := halves hd hg extra check (by native_decide)
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨⟨keep,_,st,a⟩,_,ld,c⟩ := h
  refine ⟨keep,?_,?_⟩
  · split at a
    · rw [st]
      simp [beq_iff_eq.mp a]
    exact (Bool.false_ne_true a).elim
  split at c
  · rw [ld]
    simp [beq_iff_eq.mp c]
  exact (Bool.false_ne_true c).elim

def Received (b : Block w) (f : Profile ℓ runs) (x : FA4.ThreadTape d runs u) (s : FA4.Out.Row) :=
  ∀ extra : Bool, ∃ j, j < (runs u).length ∧
    f.pos u j = b.tail (start b.g+extra.toNat) ∧
    (x.st (j+1)).regs (dst b.g+extra.toNat) = some (if extra then s.m else s.sum)

theorem receive (A : Iteration H b t R s) (hz : b.z+1 = 1+w.extra b.tile)
    (hm : s.m < 2^32) (cu : Matrix.Correction w u) (hu : u.2.val = 256+t.2.val%128) :
    Received b f (tape u) s := by
  obtain ⟨n,j,B⟩ := A.registers
  obtain ⟨l,hl,left⟩ := H.listed A.soft.home (A.soft.tail _)
  have join : b.tail = b.afterKey := by funext pc; simp [Block.tail,Block.afterKey,hz]
  have left' := left
  rw [join] at left'
  have mem := A.soft.tail (f.wins t)
  rw [join] at mem
  obtain ⟨max,sum⟩ := B.carry H A.soft hl left' mem (by decide)
  intro extra
  let c : Stats.Cell w := ⟨b.tile,b.z,t.2,extra,Nat.le_of_lt_succ b.ht,
    by omega,fun _ => by omega,A.soft.low⟩
  have send : c.Uses t true := ⟨A.soft.home,rfl⟩
  have recv : c.Uses u false := ⟨cu.home,hu⟩
  have st : c.point true = b.tail (5209+extra.toNat) := by
    simp [c,Stats.Cell.point,Block.tail,hz]
  have ld : c.point false = b.tail (start b.g+extra.toNat) := by
    simp [c,Stats.Cell.point,Block.tail,hz,A.soft.group,start]
  obtain ⟨i,hi,pi⟩ := H.reached A.soft.home (H.stats.prior send)
  obtain ⟨k,hk,pk⟩ := H.reached cu.home (H.stats.prior recv)
  obtain ⟨test,⟨addr,line⟩,src,line'⟩ := checked H.decode b.hg extra
  let reg := if extra then 1870 else 2746
  have eq := Profile.keeps (x:=tape t) (f:=f) (fun hk => H.pc hk rfl)
    hl hi left (pi.trans st) (by omega) test reg (by simp [reg])
  have value : ((tape t).st i).regs reg = some (if extra then s.m else s.sum) := by
    rw [eq]
    cases extra
    · exact sum
    exact max
  refine ⟨k,hk,pk.trans ld,?_⟩
  apply (H.channel send recv).receive H.matrix.events H.matrix.admitted hi pi
    (x:=tape t) (addr:=addr) _ value (by split; exact hm; exact A.width.1) hk pk (addr':=src)
  · rw [H.pc hk pk,ld]
    exact line'
  rw [H.pc hi pi,st]
  exact line

end Tail

structure Tail (H : TileRun w f tape G) (b : Block w) (u : Thread ℓ)
    (R : AtRow w b.tile i h a) (s : FA4.Out.Row) : Prop where
  final : b.z+1 = 1+w.extra b.tile
  lane : Matrix.Correction w u
  row : i = 256*(i/256)+128*b.g+u.2.val%128
  words : Tail.Received b f (tape u) s
  run : ∀ e < 128, ∀ hu : κ bf16 (1/2^126) ℓ d (kept ℓ i) i h a ≤ 2^10,
    Stream (Values.column H.values H.shape R.query e hu) (visits ℓ i-1) s
      (Result f G b true (u.2.val%128) e)

theorem TileRun.tail (H : TileRun w f tape G) (R : AtRow w b.tile i h a)
    (hg : b.g = i%256/128) (hz : b.z+1 = 1+w.extra b.tile) : ∃ u s, Tail H b u R s := by
  obtain ⟨t,ht,soft⟩ := H.matrix.lane (i%256) (by omega)
  have hb : Matrix.Soft b t := ⟨ht,by rw [soft,hg]⟩
  obtain ⟨s,A,hm,run⟩ := H.stream R hb (by omega)
  obtain ⟨u,home,hu⟩ := H.matrix.lane (256+t.2.val%128) (by omega)
  have cu : Matrix.Correction w u := ⟨home,by omega⟩
  refine ⟨u,s,hz,cu,by omega,Tail.receive A hz hm cu hu,?_⟩
  rw [show u.2.val%128 = t.2.val%128 by omega,← H.visits_eq R,← hz,Nat.add_sub_cancel]
  exact run

#print axioms TileRun.tail
end Lachesis.FA4Clc.Proof
