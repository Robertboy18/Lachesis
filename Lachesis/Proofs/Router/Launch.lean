import Proofs.Router.Collective
import Proofs.Router.Arguments

/-!
# Lane, group and expert indices

PC 6 broadcasts the warp number. The two shape fields of the argument
make both range predicates true in all 256 threads.
-/

namespace Lachesis.Router
open Front

variable {ℓ : KLaunch} {d : KDecoded}

def launchRegs (y : Challenge ℓ d) : Regs :=
  [(2,256),(3,ℓ.grid.1),(5,262144),(6,524288),(7,y.t.2.val),
   (8,y.t.2.val%32),(10,y.t.2.val/32),(13,y.t.2.val),(14,8),(17,1),(18,0),
   (19,y.t.1.val),(20,256)]

def beforeCount (y : Challenge ℓ d) (bias : Nat) : Regs := launchRegs y ++ [(34,bias)]

private theorem firstWarp (y : Challenge ℓ d) :
    Point y 7 1 0 0 [(1,y.t.1.val),(2,256),(3,ℓ.grid.1),(5,262144),(6,524288),
      (7,y.t.2.val),(8,y.t.2.val%32),(10,y.t.2.val/32)] := by
  have ht := y.threads
  have h := Point.start y
  router_alu h 5
  have h := h.pin (w := y.t.2.val%32) (by
    change (y.t.2.val &&& (2^5-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega)
  router_alu h 1
  have h := h.pin (w := y.t.2.val/32) (by
    change (y.t.2.val % 2^32) >>> 5 = _
    rw [Nat.shiftRight_eq_div_pow]; omega)
  have hn : 0 < rounds y.t.2.val := by unfold rounds; split <;> decide
  obtain ⟨_,hg,o,ho,h⟩ := h.shuffle rfl rfl (by decide) (by decide) hn (by decide)
    (by constructor <;> simp [meetingPc,groupLow,expertLow] <;> omega)
  have he := (hg.sent ho).warp rfl
  rw [he] at h
  exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem launch (y : Challenge ℓ d) : Point y 16 1 0 0 (launchRegs y) := by
  have ht := y.threads
  have h := (firstWarp y).arg rfl rfl (by decide) (by decide) 192 rfl
    (by decide) (by decide) (by decide) (by decide)
  rw [y.hc.perGroup] at h
  router_alu h 1
  have h := h.pin (w := y.t.2.val) (by
    change (y.t.2.val/32 * 32 + y.t.2.val%32) % 2^32 = _
    omega)
  have h := h.arg rfl rfl (by decide) (by decide) 188 rfl
    (by decide) (by decide) (by decide) (by decide)
  rw [y.hc.groups] at h
  router_alu h 1
  have h := h.pin (w := 1) (by
    change AluOp.apply (.setp .lt 32 true) [y.t.2.val/32,8] = _
    rw [setp_s32 (by omega) (by decide),ite_eq_left]
    simp [Cmp.test]; omega)
  router_alu h 1
  have h := h.pin (w := 1) (by
    change AluOp.apply (.setp .lt 32 true) [y.t.2.val%32,32] = _
    rw [setp_s32 (by omega) (by decide),ite_eq_left]
    simp [Cmp.test]; omega)
  router_alu h 3
  have h := h.arg rfl rfl (by decide) (by decide) 100 rfl
    (by decide) (by decide) (by decide) (by decide)
  rw [y.hc.experts] at h
  exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

#print axioms launch

end Lachesis.Router
