import Proofs.FA4.Flow.Describe
import Proofs.FA4.Global
import Proofs.FA4.Staging.Events
import Proofs.FA4.Matrix.Data

/-!
# From records to footprints

The name supplied by the execution picks the instruction, including for the
payload and signal of an asynchronous operation. Keep the event even if its
transfer was clipped to no bytes. Non-access events can still mention a
rendezvous word.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Front (KDecoded KLaunch Loc)
open Lachesis.Warp (env_meet)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}

inductive Footprint (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (e : E) : Prop where
  | parameter (data : G.Data e) (read : ¬G.Writes e)
      (where_ : ∀ l, G.In e l → ∃ v ∈ d.params, ∃ b, l = .byte v.name none b)
  | sync (ne : G.IsMemOp e → G.fp e ≠ []) (where_ : ∀ l, G.In e l → SyncWord l)
  | register (h : Meetings.Join f G e)
  | alloc {c : Nat} (h : Allocator.FromAllocator f G e) (ne : G.fp e ≠ [])
      (where_ : ∀ l, G.In e l → Managed c l)
  | matrix {t p i} (h : Matrix.Touch f G t p i e)
  | stage (h : Staging.Touch d f G e)
  | stats (h : (Stats.cells ℓ).Touch f G e)
  | heap (h : Global.Touch d f G e)

variable {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i k j : Nat} {r : StepOut Loc} {table : Census} {e : E}

private theorem mem {α} {xs : List (List α)} {a : α}
    (hx : (xs[k]?).bind (·[j]?) = some a) : ∃ s ∈ xs, a ∈ s := by
  obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp hx
  exact ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩

private theorem meet {c w m : Nat} (h : G.fp e = [.meet c w m]) : Footprint d f G e := by
  refine .sync (by simp [h]) (fun _ hl => .inr ⟨c,w,m,?_⟩)
  exact List.mem_singleton.mp (show _ ∈ [_] from h ▸ (show _ ∈ G.fp e from hl))

private theorem own (h : Book (inspectAll table) d f) {a : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,i) k (.acc a)) (hr : (runs t)[i]? = some r)
    (hb : (r.own[k]?).bind (·[j]?) = some (.acc a)) : Footprint d f G e := by
  obtain ⟨s,hs,ha⟩ := mem hb
  have hfp : G.fp e = a.fp := by simp [Exec.fp,he,Ev.fp]
  cases (h.describe hr).2 with
  | parameter ht =>
    rcases ht.2 _ hs _ ha with h | ⟨ls,v,heq,hl⟩
    · cases h
    obtain rfl := Ev.acc.inj heq
    exact .parameter (.read he) (by simp [Exec.Writes,Exec.acc?,he,Op.writes])
      (by simpa only [Exec.In,hfp] using hl)
  | sync ht =>
    obtain ⟨hl,hn⟩ := ht.1 _ hs _ ha
    rw [show (Ev.acc a).fp = a.fp from rfl,← hfp] at hl
    exact .sync (fun _ => hfp.symm ▸ hn _ rfl) hl
  | alloc hp =>
    obtain ⟨hl,hn⟩ := (managed_record (h.allocator allocation) hr hp).2.2 _ hs _ ha
    have hx : Protocol.At f G t (f.pos t i) k e :=
      ⟨i,_,(List.getElem?_eq_some_iff.mp hr).1,rfl,he⟩
    rw [show (Ev.acc a).fp = a.fp from rfl,← hfp] at hl
    exact .alloc ⟨_,_,_,hx,by simpa [resource,or_assoc] using hp⟩ (hfp.symm ▸ hn _ rfl) hl
  | matrix ht =>
    obtain ⟨m,heq,_⟩ := ht.touch_own hb
    exact meet (hfp.trans heq)
  | stage ht => exact .stage (Staging.Records.touch_own he hr hb ht)
  | stats ht => exact .stats (Stats.Records.touch_own he hr hb ht)
  | lse ht => exact .heap (.lse he hr hb ht)
  | warp hv hi hm hp hpc ht =>
    rcases ht.own hb with ⟨_,_,hx⟩ | ⟨_,_,hx⟩ | ⟨_,_,hx⟩ | ⟨_,_,_,_,hx⟩
    · cases hx
    · cases hx; exact meet hfp
    · cases hx; exact meet hfp
    · have hl : G.In e (.wg t.1 (t.2.val/128)) := by rw [Exec.In,hfp,Ev.acc.inj hx]; exact List.Mem.head _
      exact .register (ht.join h.input.decode h.input.contract hr hv hi hm hp hpc he hb hl)

private theorem unit (h : Book (inspectAll table) d f) (hx : (ℓ.prog d).Executes runs G)
    {z : E} {a : Access Loc E .unit} (he : G.ev e = .unit z a) : Footprint d f G e := by
  obtain ⟨name,hinj,_,hn,_⟩ := hx.upTo
  obtain ⟨t,n,u,j,r,b,_,hr,hb,hi,ha⟩ := Prog.unit_name hn he
  obtain ⟨s,hs,hm⟩ := mem hb
  have hz (hu : r.unit = []) : Footprint d f G e := by simp [hu] at hs
  cases (h.describe hr).2 with
  | parameter ht => exact hz ht.1
  | alloc hp => exact hz (managed_record (h.allocator allocation) hr hp).2.1
  | stats ht => exact hz ht.units
  | lse ht => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := ht; exact hz rfl
  | warp _ _ _ _ _ ht => exact hz ht.unit
  | matrix ht => exact .matrix (Matrix.Records.touch hn he hr hb hi ha ht)
  | sync ht =>
    obtain ⟨hl,hne⟩ := ht.2 _ hs _ hm
    have hfp : G.fp e = b.fp := by rw [Exec.fp,he]; exact (Access.mk.inj ha).1
    rw [← hfp] at hl hne
    exact .sync (fun _ => hne) hl
  | stage ht =>
    rcases Staging.Records.touch_unit hinj hn he hr hb hi ha ht with hs | hs | hs | ⟨off,ho,v,hs⟩
    · exact .stage hs
    · exact .heap (.input hs)
    · exact .heap (.shipped hs)
    have hfp : G.fp e = mbFp t.1 off := by rw [Exec.fp,hs]; rfl
    refine .sync (by simp [hfp,mbFp]) (fun l hl => .inl ?_)
    rw [Exec.In,hfp] at hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hj
    change ¬240 ≤ off+j
    omega

theorem Book.footprint (h : Book (inspectAll table) d f) (hx : (ℓ.prog d).Executes runs G)
    (hi : ¬G.IsInit e) : Footprint d f G e := by
  cases he : G.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit => exact unit h hx he
  | own t rec k x =>
    obtain ⟨i,j,r,rfl,hr,hb⟩ := hx.upTo.own_at he
    cases x with
    | acc => exact own h he hr hb
    | meet l o ins =>
      obtain ⟨x,b,_⟩ := h.pages t
      obtain ⟨_,_,_,_,H⟩ := Warp.stepFacts (x.step hr)
      have hl := (H.meet l o ins ⟨k,j,hb⟩).2.2.1
      rw [env_meet] at hl
      exact meet (by rw [Exec.fp,he,hl]; rfl)
    | _ =>
      exact .sync (by simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he])
        (by simp [Exec.In,Exec.fp,he,Ev.fp])

end Lachesis.FA4.Cut
