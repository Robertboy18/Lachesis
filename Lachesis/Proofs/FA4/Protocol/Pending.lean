import Proofs.FA4.Protocol.Answer

/-! # A blocked thread at a protocol word must be at a labelled wait -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {q : E}

theorem Trace.pending (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hb : G.blocks q) (hl : ∃ l, G.In q l ∧ ¬OffWord l) :
    ∃ t p s w m, Label f t p s ∧ s.returns = some (w,m) ∧ WaitAt f G t p s q := by
  cases ht.project hx q with
  | initial hi =>
    obtain ⟨_,_,he⟩ := hi
    simp [Exec.blocks,Exec.acc?,he] at hb
  | outside off _ =>
    obtain ⟨l,hi,hn⟩ := hl
    exact (hn (off l hi)).elim
  | fresh hl hq | test hl hq =>
    obtain ⟨i,_,hi,hpos,hrec⟩ := ht.record hq.reached hl
    obtain ⟨_,_,rfl⟩ := hrec
    have he := hq.single hx hi hpos (by rfl)
    simp [Exec.blocks,Exec.acc?,he,Op.blocks] at hb
  | update hl hs hq =>
    obtain ⟨_,_,u,_,he,hu⟩ := (hq.update ht hx hl hs).2
    cases u with
    | none => simp [Exec.blocks,he,Op.blocks] at hb
    | some u => cases u <;> first | contradiction | simp [Exec.blocks,he,Op.blocks] at hb
  | wait hl hs hq => exact ⟨_,_,_,_,_,hl,hs,hq⟩

end Lachesis.FA4.Protocol
