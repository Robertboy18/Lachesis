import Proofs.FA4.Protocol.Chain

/-! # One link of a hand-off, with the contributor's position recovered -/

namespace Lachesis.FA4.Protocol

variable {n k t i j m : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}
  {goal : Slot → Prop} {x : Slot}

def Realized (n k : Nat) (x : Slot) : Prop :=
  ∃ t wins p s, x.Fits t wins p ∧ siteAt n k t wins p = some s

theorem realized (hk : 0 < k) (hl : siteAt n k t wins p = some s) (hs : s.sends = some (w,m,j)) :
    Realized n k (slot n k w m j) := ⟨_,_,_,_,(fits hk hl).get hs,hl⟩

theorem Realized.tile {pc : Nat} (h : Realized n k x)
    (hp : ∀ u win p, x.Fits u win p → p = ⟨i+1,j,pc⟩)
    (hd : ∀ u win, Site.drain n k u win pc = none) : i < n := by
  obtain ⟨u,win,p,s,hf,hl⟩ := h
  cases hp _ _ _ hf
  simp only [siteAt,Nat.succ_ne_zero,ite_false,hd] at hl
  split at hl <;> first | omega | simp at hl

theorem Realized.elect {warp pc : Nat} (h : Realized n k (.elect warp ⟨i+1,j,pc⟩))
    (hd : ∀ u win, Site.drain n k u win pc = none) : i < n :=
  h.tile (fun _ _ _ hf => hf.2.2) hd

theorem Realized.lane {u pc : Nat} (h : Realized n k (.lane u ⟨i+1,j,pc⟩))
    (hd : ∀ u win, Site.drain n k u win pc = none) : i < n :=
  h.tile (fun _ _ _ hf => hf.2) hd

theorem Chain.next (hr : BeforeSlot n k w (m+1) x)
    (tail : Chain n k goal (slot n k w m 0)) : Chain n k goal x :=
  .via hr (Nat.lt_succ_self _) (Exec.Protocol.Mode.valid_slots w.mode_valid) tail

theorem Protected.first (hk : 0 < k)
    (h : Realized n k (slot n k w m 0) → Chain n k (Guards t p) (slot n k w m 0)) :
    Protected n k t p w m :=
  ⟨0,Exec.Protocol.Mode.valid_slots w.mode_valid,fun _ _ _ _ hl hs => h (realized hk hl hs)⟩

theorem Protected.direct (h : Guards t p (slot n k w m 0)) :
    Protected n k t p w m :=
  ⟨0,Exec.Protocol.Mode.valid_slots w.mode_valid,fun _ _ _ _ _ _ => .here h⟩

end Lachesis.FA4.Protocol
