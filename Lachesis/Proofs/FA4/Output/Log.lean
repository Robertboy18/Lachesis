import Proofs.FA4.Output.Log.Store
import Proofs.FA4.Output.Ends
import Proofs.FA4.Output.Statistics.Path
import Proofs.FA4.Output.Normalize.Lane

/-! # The LSE word

The executed write exists before imposing a numerical hypothesis on
the sum. With a positive finite sum, its nonzero predicate selects the
product of the scalar FMA and the binary32 constant for ln 2.
A zero sum selects negative infinity even if the scale is finite.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Flow
open Lachesis.Float (f32)
open Origin (Gives Refines)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {c : Nat} {b : Block ℓ c}
  {i j d₁ d₂ sum m : Nat} {addr₁ addr₂ : Src Reg} {rows : List Cut.Row} {ls : List Loc}

theorem Log.arithmetic_at {a p q log : Origin} {n z scale : Nat}
    (h : Gives x n (Log.value a p q log) z) (ha : Refines x n a {sum}) (hp : Refines x n p {m})
    (hq : Refines x n q {scale}) :
    ∃ g y w, Gives x n log g ∧ (Softmax.single .fma).gives [scale,m,g] y ∧
      (Softmax.single .mul).gives [y,0x3f317218] w ∧
      z%2^32 = if Normalize.nonzero.apply [sum,0] = 0 then 0xff800000 else w := by
  unfold Log.value at h
  obtain ⟨w,_,t,hw,hneg,ht,hs⟩ := h.ternary
  have ht' : t = Normalize.nonzero.apply [sum,0] :=
    Refines.binary (o := Normalize.nonzero) rfl ha (Refines.imm 0) ht
  obtain ⟨y,_,hy,hc,hmul⟩ := hw.binary
  obtain ⟨s,r,g,hs',hr,hg,hfma⟩ := hy.ternary
  rw [show s = scale from hq hs',show r = m from hp hr] at hfma
  rw [hc.imm] at hmul
  refine ⟨g,y,w,hg,hfma,hmul,?_⟩
  rw [Origin.determined rfl hs,ht',hneg.imm,AluOp.apply]
  split
  · rfl
  · exact Nat.mod_eq_of_lt (AluOp.gives_f32_lt hmul)

private theorem Log.arithmetic {a p q : Origin} {n z scale : Nat}
    (h : Gives x n (Log.value a p q) z) (ha : Refines x n a {sum}) (hp : Refines x n p {m})
    (hq : Refines x n q {scale}) :
    ∃ g y w, Float.Holds .lg2 true [sum] g ∧ (Softmax.single .fma).gives [scale,m,g] y ∧
      (Softmax.single .mul).gives [y,0x3f317218] w ∧
      z%2^32 = if Normalize.nonzero.apply [sum,0] = 0 then 0xff800000 else w := by
  obtain ⟨g,y,w,hg,hfma,hmul,he⟩ := Log.arithmetic_at h ha hp hq
  exact ⟨g,y,w,ha.approx hg,hfma,hmul,he⟩

theorem Log.stored_word {cs : List Flow.Line} {n k ptr z : Nat} {v : Origin}
    {cut : Nat → Bool}
    {r : StepOut Loc}
    (events : (ℓ.prog d).Executes runs G) (ends : Endpoints G)
    (hbytes : bytesAt ℓ ptr 4 = some ls)
    (seg : Origin.Segment x n cs)
    (store : Origin.stored cs (Origin.tables cut cs) k 0 4 v)
    (hr : (runs u)[n+k]? = some r)
    (hw : r.own[0]?.bind (·[0]?) = some (.acc ⟨ls,.write .weak z⟩)) :
    ∃ y, Gives x n v y ∧ ∀ w, Ends G ls w ↔ w = y%2^32 := by
  obtain ⟨ev,hev⟩ := events.own_of hr hw
  obtain ⟨v,hv,rfl⟩ := seg.store store hr hw
  refine ⟨v,hv,ends.whole (w := ev) hbytes ?_ ?_ ?_ ?_ (Nat.mod_lt _ (by decide))⟩
  · simp [Exec.IsInit,hev]
  · rw [Exec.Writes,hev,Exec.acc?,hev]; rfl
  · rw [Exec.fp,hev]; rfl
  · simp [Exec.wv,Exec.acc?,hev]

theorem Log.output {cs : List Flow.Line} {n k ptr z a p q : Nat} {A B C : Origin}
    {r : StepOut Loc}
    (events : (ℓ.prog d).Executes runs G) (ends : Endpoints G)
    (hbytes : bytesAt ℓ ptr 4 = some ls)
    (seg : Origin.Segment x n cs)
    (store : Origin.stored cs (Origin.tables (fun _ => false) cs) k 0 4 (Log.value A B C))
    (hr : (runs u)[n+k]? = some r)
    (hw : r.own[0]?.bind (·[0]?) = some (.acc ⟨ls,.write .weak z⟩))
    (ha : Refines x n A {a}) (hp : Refines x n B {p}) (hq : Refines x n C {q}) :
    ∃ z < 2^32, (∀ v, Ends G ls v ↔ v = z) ∧
      ∃ g y w, Float.Holds .lg2 true [a] g ∧
        (Softmax.single .fma).gives [q,p,g] y ∧ (Softmax.single .mul).gives [y,0x3f317218] w ∧
        z = if Normalize.nonzero.apply [a,0] = 0 then 0xff800000 else w := by
  obtain ⟨v,hv,he⟩ := Log.stored_word events ends hbytes seg store hr hw
  exact ⟨v%2^32,Nat.mod_lt _ (by decide),he,Log.arithmetic hv ha hp hq⟩

theorem History.log_trace (H : History d f G) (ht : Matrix.Correction c u)
    (hz : b.z+1 = keys ℓ)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hi : i < (runs u).length) (hpos : f.pos u i = b.afterKey (Normalize.start b.g))
    (hl : d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁))
    (hs : (x.st (i+1)).regs d₁ = some sum)
    (hj : j < (runs u).length) (hpos' : f.pos u j = b.afterKey (Normalize.start b.g+1))
    (hm : (x.st (j+1)).regs d₂ = some m)
    (hq : seqQ ℓ < 2^31)
    (hrow : 256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128) < seqQ ℓ)
    (hbytes : bytesAt ℓ (lseAt ℓ (256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128))
        (head ℓ (work ℓ c b.tile)) (batch ℓ (work ℓ c b.tile))) 4 = some ls) :
    ∃ n, Origin.Segment x n (Log.code d b.g) ∧
      (∀ k ≤ (Log.code d b.g).length, (x.st (n+k)).pc = Log.first+k) ∧
      Refines x n (.source (Log.off b.g+1) (.reg d₁)) {sum} ∧
      Refines x n (.source (Log.off b.g+1+1) (.reg d₂)) {m} ∧
      Refines x n (Log.factor d b.g) {arg ℓ 9 0 4} ∧
      ∃ r z, (runs u)[n+Log.store d b.g]? = some r ∧
        r.own[0]?.bind (·[0]?) = some (.acc ⟨ls,.write .weak z⟩) := by
  have tile : b.tile < passes ℓ u.1 := by rw [ht.cta]; exact b.ht
  rw [show work ℓ c b.tile = work ℓ u.1 b.tile by rw [ht.cta]] at hrow hbytes
  have hm' : f.pos u i = Log.mark ℓ b.g b.tile := by rw [hpos]; simp [Log.mark,Block.afterKey,hz]
  obtain ⟨n,hn,seg,hb,pc⟩ := Log.path H ht hp b.hg hl hi hm' tile hq hrow
  have hd := H.book.input.decode
  obtain ⟨hscale,r,z,hr,hw⟩ := Log.record hd H.book.input.contract ht b.hg tile hq hrow hbytes seg hb
  refine ⟨n,seg,pc,?_,?_,hscale,r,z,hr,hw⟩
  · intro w hw
    rw [Origin.gives_source,← Nat.add_assoc,hn] at hw
    exact Option.some.inj (hw.symm.trans hs)
  · intro w hw
    rw [Origin.gives_source,← Nat.add_assoc,← Nat.add_assoc,hn,
        Profile.adjacent hi hj hpos hpos'] at hw
    exact Option.some.inj (hw.symm.trans hm)

theorem History.log_store (H : History d f G) (ht : Matrix.Correction c u)
    (hz : b.z+1 = keys ℓ)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hi : i < (runs u).length) (hpos : f.pos u i = b.afterKey (Normalize.start b.g))
    (hl : d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁))
    (hs : (x.st (i+1)).regs d₁ = some sum)
    (hj : j < (runs u).length) (hpos' : f.pos u j = b.afterKey (Normalize.start b.g+1))
    (hl' : d.body[Normalize.start b.g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] addr₂))
    (hm : (x.st (j+1)).regs d₂ = some m)
    (hq : seqQ ℓ < 2^31)
    (hrow : 256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128) < seqQ ℓ)
    (hbytes : bytesAt ℓ (lseAt ℓ (256*query ℓ (work ℓ c b.tile)+(128*b.g+u.2.val%128))
        (head ℓ (work ℓ c b.tile)) (batch ℓ (work ℓ c b.tile))) 4 = some ls) :
    ∃ z < 2^32, (∀ v, Ends G ls v ↔ v = z) ∧
      ∃ g y w, Float.Holds .lg2 true [sum] g ∧
        (Softmax.single .fma).gives [arg ℓ 9 0 4,m,g] y ∧
        (Softmax.single .mul).gives [y,0x3f317218] w ∧
        z = if Normalize.nonzero.apply [sum,0] = 0 then 0xff800000 else w := by
  obtain ⟨_,seg,_,s,p,hscale,_,_,hr,hw⟩ :=
    H.log_trace ht hz hp hi hpos hl hs hj hpos' hm hq hrow hbytes
  exact Log.output H.matrix.events H.endpoints hbytes seg
    (Log.stored H.book.input.decode b.hg hl hl') hr hw s p hscale

#print axioms History.log_store

end Lachesis.FA4.Out
