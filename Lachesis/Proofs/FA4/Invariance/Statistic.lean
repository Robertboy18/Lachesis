import Proofs.FA4.Invariance.Stores

/-!
# The logarithm on the correction tape

A positive denominator selects the computed product at the scalar
global store. The same two actual loads supply its statistic words.
-/

namespace Lachesis.FA4.Out.Exact.Statistic

open Lachesis.Front Lachesis.Flow
open Lachesis.Float (f32)
open Lachesis.FA4.Matrix (Block)
open Log

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs} {φ : Nat → List Nat → Nat}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {c : Nat} {b : Block ℓ c}
  {i j d₁ d₂ sum m l : Nat} {addr₁ addr₂ : Src Reg} {rows : List Cut.Row} {ls : List Loc}

theorem statistic (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) (fixed : FixedApprox φ x)
    (hi : i < (runs u).length) (hpos : f.pos u i = b.afterKey (Normalize.start b.g))
    (hl : d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁))
    (hs : (x.st (i+1)).regs d₁ = some sum)
    (hj : j < (runs u).length) (hpos' : f.pos u j = b.afterKey (Normalize.start b.g+1))
    (hl' : d.body[Normalize.start b.g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] addr₂))
    (hm : (x.st (j+1)).regs d₂ = some m)
    (hq : seqQ ℓ < 2^31)
    (hrow : 256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128) < seqQ ℓ)
    (hbytes : bytesAt ℓ (lseAt ℓ (256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128))
      (head ℓ (work ℓ c b.tile)) (batch ℓ (work ℓ c b.tile))) 4 = some ls)
    (hend : Ends G ls l) (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum) :
    let g := φ (first+index d b.g) [sum]
    ∃ y, (Softmax.single .fma).gives [arg ℓ 9 0 4,m,g] y ∧
      (Softmax.single .mul).gives [y,0x3f317218] l := by
  obtain ⟨_,seg,pc,s,p,hscale,_,_,hr,hw⟩ :=
    H.log_trace ht hz hp hi hpos hl hs hj hpos' hm hq hrow hbytes
  have hd := H.book.input.decode
  have ok := (stores hd b.hg).2
  obtain ⟨h₁,h₂⟩ := Log.sources hd b.hg hl hl'
  simp only [Statistic.check,Bool.and_eq_true] at ok
  rw [← h₁] at s
  rw [← h₂] at p
  have saved := (observe fixed seg (fun k hk => pc k hk.le) ok.1 s).1
  obtain ⟨v,hv,endv⟩ := Log.stored_word H.matrix.events H.endpoints hbytes seg ok.2 hr hw
  obtain ⟨g,y,w,hg,hfma,hmul,select⟩ := Log.arithmetic_at hv s p hscale
  rw [Normalize.test hf hu,ite_eq_right (by decide : (1:Nat) ≠ 0)] at select
  rw [Set.mem_singleton_iff.mp (saved hg)] at hfma
  rw [(endv l).mp hend,select]
  exact ⟨y,hfma,hmul⟩

#print axioms statistic

end Lachesis.FA4.Out.Exact.Statistic
