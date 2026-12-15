import Proofs.FA4.Allocator.Trace
import Proofs.FA4.Flow.View

/-! # Warp-only instructions and setmaxnreg

The control proof supplies an instruction and its port. Only a register
round can touch a location besides the meeting word. Even a failed
rendezvous emits just the meeting or its synchronization stages.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow Lachesis.Warp
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {v v' : State} {r : StepOut Loc} {c : Effect}

namespace Meetings

def handles : Tag → Bool
  | .shuffle | .elect | .ballot | .barWarp | .setmaxnreg => true
  | _ => false

inductive AtPort (e : Env Nat Loc) (v : State) : Tag → Instr Nat → Prop
  | shuffle {d p a x} (h : v.val e a = some x) :
      AtPort e v .shuffle (.shfl .idx d p a (.imm 0) (.imm 31) (.imm full))
  | elect {d p} : AtPort e v .elect (.elect d p (.imm full))
  | ballot {d a x} (h : v.val e a = some x) : AtPort e v .ballot (.vote .ballot d a false (.imm full))
  | barrier : AtPort e v .barWarp (.barWarp (.imm full))
  | register : AtPort e v .setmaxnreg .setmaxnreg

set_option maxHeartbeats 800000 in
theorem at_port {e : Env Nat Loc} {z : Instr Nat} {ds : List Nat}
    (hm : Matches e v z c ds) (ht : handles c.tag) : AtPort e v c.tag z := by
  obtain ⟨tag,ns⟩ := c
  obtain ⟨args,data,h,ha,hd⟩ := hm
  fun_cases port z <;> simp_all only [port,↓reduceIte,Option.some.injEq,Port.mk.injEq,reduceCtorEq]
  all_goals obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  all_goals try cases ht
  all_goals first
    | exact .elect
    | exact .barrier
    | exact .register
    | (simp [List.mapM_cons,Option.bind_eq_some_iff] at ha
       obtain ⟨_,hv,_⟩ := ha
       exact .shuffle hv)
    | (simp [List.mapM_cons,Option.isSome_iff_exists,Option.bind_eq_some_iff] at hd
       obtain ⟨_,hv⟩ := hd
       exact .ballot hv)

def regAt (t : Thread ℓ) (v : State) (mask : Nat) (u : Val) : Ev Loc :=
  .acc ⟨[.wg t.1 (t.2.val/128)],.rmw .weak (.wg v.pc (t.2.val%128) mask) none u⟩

inductive Record (d : KDecoded) (t : Thread ℓ) (v : State) (tag : Tag) :
    StepOut Loc → State → Prop
  | fault (x ins) {v'} (h : v'.fault = true) :
      Record d t v tag ⟨[[meetEv ((ℓ.prog d).env t) v x ins]],[]⟩ v'
  | sync (x ord mt) {v'} (h : tag ≠ .setmaxnreg) :
      Record d t v tag ⟨syncEvs ((ℓ.prog d).env t) v x ord mt,[]⟩ v'
  | reg (mt u) {v'} (h : tag = .setmaxnreg) :
      Record d t v tag ⟨syncEvs ((ℓ.prog d).env t) v 0 false mt ++
        [[regAt t v ((ℓ.prog d).env t).wgLanes u]],[]⟩ v'

private theorem synced {z : Instr Nat} {x : Nat} {ord : Bool} {mt : Meet} {u : Option State} {tag : Tag}
    (ht : tag ≠ .setmaxnreg)
    (h : meetStep ((ℓ.prog d).env t) v z x ord mt [] u = some (r,v')) : Record d t v tag r v' := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h
  · exact .sync _ _ _ ht
  · exact .fault _ _ rfl

theorem record (hs : Seen ((ℓ.prog d).env t) v (some c)) (ht : handles c.tag)
    (hv : Valid ((ℓ.prog d).env t) v r v') : Record d t v c.tag r v' := by
  obtain ⟨z,ds,⟨g,hg,hon⟩,hm⟩ := hs
  have h := took hg hon (stepFacts hv).1 hv
  have hp := at_port hm ht
  generalize c.tag = tag at hp ⊢
  cases hp
  all_goals obtain ⟨choice,h⟩ := h
  case shuffle =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact synced (by decide) h
  case elect =>
    obtain ⟨mt,x⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact synced (by decide) h
  case ballot =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact synced (by decide) h
  case barrier => exact synced (by decide) h
  case register =>
    obtain ⟨mt,u⟩ := choice
    have hw : ((ℓ.prog d).env t).wg = some (.wg t.1 (t.2.val/128)) := rfl
    simp only [Instr.step,hw,Option.bind_eq_bind,Option.bind_some] at h
    rcases meetStep_cases h with ⟨_,rfl,_⟩ | ⟨_,rfl,rfl⟩
    · exact .reg mt u rfl
    · exact .fault _ _ rfl

variable {tag : Tag} {k j : Nat} {a : Ev Loc}

theorem Record.unit (h : Record d t v tag r v') : r.unit = [] := by cases h <;> rfl

theorem Record.own (h : Record d t v tag r v')
    (ha : (r.own[k]?).bind (·[j]?) = some a) :
    (∃ x ins, a = meetEv ((ℓ.prog d).env t) v x ins) ∨
    (∃ sem u, a = .acc ⟨[.meet t.1 (t.2.val/32) v.meets],.rmw sem .rendezvousArrive none u⟩) ∨
    (∃ sem u, a = .acc ⟨[.meet t.1 (t.2.val/32) v.meets],
      .read sem (.wait (.reached ((ℓ.prog d).env t).peers)) u⟩) ∨
    (tag = .setmaxnreg ∧ k = 2 ∧ j = 0 ∧ ∃ u, a = regAt t v ((ℓ.prog d).env t).wgLanes u) := by
  cases h <;> rcases k with _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [syncEvs] at ha
  all_goals subst a
  all_goals first
    | exact .inl ⟨_,_,rfl⟩
    | exact .inr (.inl ⟨_,_,rfl⟩)
    | exact .inr (.inr (.inl ⟨_,_,rfl⟩))
    | exact .inr (.inr (.inr ⟨by assumption,rfl,rfl,_,rfl⟩))

theorem protocol (_hd : decodeKernelText text = .ok d) (_hc : Contract ℓ d)
    (hs : Seen ((ℓ.prog d).env t) v (some c)) (ht : handles c.tag)
    (hv : Valid ((ℓ.prog d).env t) v r v') : Records t.1 none r := by
  cases record hs ht hv <;>
    simp [Records,syncEvs,meetEv,env_meet,regAt,OtherEv,OtherAccess,OffWord]

end Meetings

private theorem off_slot (c : Nat) : ∀ l ∈ slot c, OffWord l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  simp [shared,OffWord]; omega

private theorem off_cells (c : Nat) : ∀ l ∈ rectangle c 0 128 512, OffWord l := by
  intro l hl
  simp [mem_rectangle] at hl
  obtain ⟨_,_,_,_,rfl⟩ := hl
  trivial

theorem Grant.protocol (h : Grant (ℓ.env d t.1 t.2) v t.1 r) : Records t.1 none r := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  unfold grantStages
  split <;> simp [Records,syncEvs,meetEv,OtherEv,OtherAccess,OffWord,
      show (ℓ.env d t.1 t.2).meet = .meet t.1 (t.2.val/32) by rfl]
  exact ⟨off_cells _,off_slot _⟩

theorem GiveUp.protocol (h : GiveUp (ℓ.env d t.1 t.2) v t.1 r) : Records t.1 none r := by
  obtain ⟨_,_,rfl⟩ := h
  split <;> simp [Records,syncEvs,meetEv,OtherEv,OtherAccess,OffWord,
    show (ℓ.env d t.1 t.2).meet = .meet t.1 (t.2.val/32) by rfl]

theorem Allocator.Release.protocol (h : Allocator.Release d runs t r) : Records t.1 none r := by
  obtain ⟨_,_,⟨_,_,_,_,rfl⟩ | ⟨⟨_,_,rfl⟩,_⟩⟩ := h
  · split <;> simp [Records,syncEvs,meetEv,OtherEv,OtherAccess,OffWord,
      show (ℓ.env d t.1 t.2).meet = .meet t.1 (t.2.val/32) by rfl]
    exact off_cells _
  · simp [Records,OtherEv,OffWord]

theorem Allocator.readSlot_protocol {x : Val} : Records t.1 none (Allocator.readSlot t.1 x) := by
  simp [Records,Allocator.readSlot,OtherEv,OtherAccess]
  exact off_slot _

end Lachesis.FA4
