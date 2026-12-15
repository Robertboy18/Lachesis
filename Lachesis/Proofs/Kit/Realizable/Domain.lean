import Proofs.Kit.Finish

/-!
# Two premises tested separately at this revision

The barrier condition is immediate for constant counts. The map
condition is the width used in the description of Tmap.Ok.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded}

/-- Only the count at the same warp meeting needs agreement. Distinct
warps, distinct iterations and the count at other lines are independent. -/
def Counts (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∀ j g b x wait, d.body[j]? = some (g, .bar b x wait) →
    ∀ (t u : Th ℓ) (s z : TState Reg) rs us,
      t.1 = u.1 → t.2.val / 32 = u.2.val / 32 → s.meets = z.meets →
      s.pc = j → s.pc = z.pc →
      Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s →
      Run ((ℓ.prog d).env u) ((ℓ.prog d).env u).start us z →
      g.eval ((ℓ.prog d).env t) s = some true → g.eval ((ℓ.prog d).env u) z = some true →
      ∀ a a', s.val ((ℓ.prog d).env t) x = some a → z.val ((ℓ.prog d).env u) x = some a' →
        a % 2 ^ 32 = a' % 2 ^ 32

theorem counts_of_immediate
    (hi : d.body.all fun p => match p.2 with | .bar _ x _ => (x matches .imm _) | _ => true) :
    Counts ℓ d := by
  intro j g b x w h t u s z rs us _ _ _ _ _ _ _ _ _ a a' ha ha'
  have lit := List.all_eq_true.mp hi _ (List.mem_of_getElem? h)
  cases x <;> try cases lit
  exact congrArg (· % 2 ^ 32) ((Option.some.inj ha).symm.trans (Option.some.inj ha'))

end Lachesis.Realizable
