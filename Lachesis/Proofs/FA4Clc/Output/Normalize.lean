import Proofs.FA4Clc.Output.Route
import Proofs.FA4Clc.Output.Row
import Proofs.FA4.Output.Normalize.Lane

/-! # The correction vector written for one output element

The empty-sequence arm stores literal or copied zeros. Otherwise
both packed components come from the tensor product, multiplied
by the reciprocal and rounded to bf16. For a given vector, any
other site on the alternate arm is absent from the executed trace.
-/

namespace Lachesis.FA4Clc.Proof.Tail

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ} {x : FA4.ThreadTape d runs t}
  {s r : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a}
  {u : Thread ℓ} {e : Nat}

open FA4.Out.Softmax (imm)
open Output (vectorPC)

private def readPC (g j : Nat) := 5878+353*g+84*(j/2)+35*(j%2)

private def result (D : Route) (g e : Nat) :=
  FA4.Out.Normalize.converted (fun j => D.index (readPC g j)) Stage.cast.instruction (e/2) (D.word g false)

private def blanks : List Origin :=
  let z := Origin.alu .mov [imm 0]
  [imm 0,z,.alu .mov [z]]

private def links (D : Route) (g : Nat) (z : Bool) :=
  let t := D.inputs
  (List.range 128).all fun e =>
    let pc := vectorPC g (e/8) z
    let hit := Origin.stored D.code t (D.index pc) (e%8/2) 4
    D.site pc &&
    (if z then blanks.any hit else D.site (readPC g (e/16)) && hit (result D g e)) &&
    [false,true].all fun y =>
      let alt := vectorPC g (e/8) y
      alt == pc || (List.range D.code.length).all fun k => D.pc k != alt

private theorem normalize_graph (hd : decodeKernelText text = .ok d) {g : Nat}
    (hg : g < 2) (z : Bool) : links (route d g z) g z := by
  exact halves hd hg z (fun d g z => links (route d g z) g z) (by native_decide)

theorem Path.exclusive (P : Path f (tape u) b n) (_A : Tail H b u R s) (he : e < 128)
    {z : Bool} (pos : f.reached u (b.tail (vectorPC b.g (e/8) z))) :
    vectorPC b.g (e/8) z = vectorPC b.g (e/8) (zero ℓ) := by
  have bounds := Output.vector_bounds b.hg (show e/8 < 16 by omega) z
  obtain ⟨k,hk,pc⟩ := P.seen _ (by omega) (by have := b.hg; omega) pos
  have check := List.all_eq_true.mp (normalize_graph H.decode b.hg (zero ℓ)) e (List.mem_range.mpr he)
  have cases' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 z (by cases z <;> simp)
  rcases Bool.or_eq_true_iff.mp cases' with eq|no
  · exact beq_iff_eq.mp eq
  exact (bne_iff_ne.mp (List.all_eq_true.mp no k (List.mem_range.mpr hk)) pc).elim

private theorem blank {p : Origin} {m : Nat}
    (h : p ∈ blanks) (given : Origin.Gives x n p m) : m = 0 := by
  simp only [blanks,List.mem_cons,List.not_mem_nil,or_false] at h
  have z := Origin.Refines.imm (x:=x) (i:=n) 0
  rcases h with rfl|rfl|rfl
  · exact z given
  · exact z.mov given
  exact z.mov.mov given

theorem Path.normalize (P : Path f (tape u) b n) (A : Tail H b u R s) (he : e < 128) :
    ∃ ev v, Output.Write w f G u b.tile b.g (e/8) (e%8/2) (zero ℓ) ev ∧ G.wv ev = .num v ∧
      Normalized ℓ e s (Result f G b true (u.2.val%128) e) (bits v (16*(e%2)) 16) := by
  let D := trace d b
  have check := List.all_eq_true.mp (normalize_graph H.decode b.hg (zero ℓ)) e (List.mem_range.mpr he)
  obtain ⟨site,stored⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
  obtain ⟨hit,pos⟩ := P.pos _ site
  have pc : ((tape u).st _).pc = vectorPC b.g (e/8) (zero ℓ) := H.pc hit pos
  have hr := List.getElem?_eq_getElem hit
  have look := (Output.vector_line H.output.code
    (Output.vector_mem b.hg (show e/8 < 16 by omega) (zero ℓ))).1
  rw [← pc] at look
  have vec := (H.output.vector_record hr look).2
  obtain ⟨ev,v,hov,wv,arr⟩ := FA4.Out.Normalize.component H.matrix.events hr vec
    (show e%8/2 < 4 by omega)
  refine ⟨ev,v,⟨A.lane.home,R.tile,A.lane.group,b.hg,by omega,by omega,_,_,hit,pos,hov⟩,wv,?_⟩
  split at stored
  next hz =>
    obtain ⟨p,mem,store⟩ := List.any_eq_true.mp stored
    obtain ⟨z,hz',rfl⟩ := P.segment.store store hr arr
    rw [blank mem hz']
    exact .inl ⟨beq_iff_eq.mp hz,by simp [bits]⟩
  next =>
    obtain ⟨ld,store⟩ := Bool.and_eq_true_iff.mp stored
    obtain ⟨y,hy,rfl⟩ := P.segment.store store hr arr
    have pos' : f.pos u (n+D.index (readPC b.g (e/16))) = b.lane .drain (e/16) := by
      rw [(P.pos _ ld).2]
      simp [Block.lane,Block.afterKey,A.final,Block.tail,readPC]
    right
    intro v hv
    have hw : Result f G b true (u.2.val%128) (16*(e/16)+e%16) v := by
      rwa [Nat.div_add_mod]
    have load : ∀ x, Origin.Gives (tape u) n (.tensor (D.index (readPC b.g (e/16))) (e%16)) x →
        x = v ∧ x < 2^32 := by
      intro x hg
      exact H.output_load A.lane rfl (.inr ⟨rfl,A.final⟩) (by omega) (by omega) hw pos' hg
    obtain ⟨r,hi,lo,hr,hm,hc⟩ := FA4.Out.Normalize.scalar
      (e:=e) (x:=tape u) (w:=v) (sum:=s.sum) (read:=fun j => D.index (readPC b.g j))
      (op:=Stage.cast.instruction) (p:=D.word b.g false) load (P.word A false) hy
    exact ⟨r,hi,lo,y,hr,hm,hc,bits_mod y (8*4) (16*(e%2)) 16 (by omega)⟩

#print axioms Path.normalize
end Lachesis.FA4Clc.Proof.Tail
