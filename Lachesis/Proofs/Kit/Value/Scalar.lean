import Proofs.Kit.Flow.Silent

/-! # Register words in scalar records

The address proof can identify a store or load record independently.
The same step ties its payload to a register on the actual path.
-/

namespace Lachesis

namespace Flow.Took

variable {L : Type} {e : Env Nat L} {s s' : State} {sp : Win} {a x : Src Nat}
  {k d n u : Nat} {ls : List L}

theorem stored {sem : Strength Wr}
    (h : Took e s (.st sem sp k a [x]) ⟨[[.acc ⟨ls,.write sem u⟩]],[]⟩ s')
    (hx : s.val e x = some n) :
    u = n % 2^(8*k) := by
  obtain ⟨⟨⟩,hs⟩ := h
  simp only [Instr.step,hx,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨_,_,fp,_,_,hy,hm,-⟩ := hs
  simp at hy
  subst_vars
  cases fp <;> simp at hm
  exact hm.2.symm

theorem received {sem : Strength Rd}
    (h : Took e s (.ld sem sp k [d] a) ⟨[[.acc ⟨ls,.read sem .ret (.num n)⟩]],[]⟩ s') :
    s'.regs d = some (n % 2^(8*k)) := by
  obtain ⟨cs,hs⟩ := h
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨_,_,fp,_,⟨⟩,hg,hm,he⟩ := hs
  obtain ⟨hlen,hl⟩ := (Option.guard_eq_some' _).mp hg
  obtain ⟨⟨v,y⟩,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hy := hl (v,y) (by simp)
  cases fp <;> simp at hm
  obtain ⟨_,rfl⟩ := hm
  rw [← he]
  simp [TState.adv,TState.set,show y = n % 2^(8*k) from hy]

#print axioms stored
#print axioms received

end Flow.Took
end Lachesis
