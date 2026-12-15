import Proofs.Kit.Launch
import Proofs.Kit.Events
import Proofs.Kit.Round

/-!
# Kernel proofs: clusters that share nothing written compose

A grid of clusters that share nothing written is many independent programs. This module proves that a program is safe
(`Prog.Safe`) when each cluster's program (`restrict`: the others' threads have no code) is and an object held at the
start has a thread to release it (`safe_of_clusters`), and so a kernel launch when each cluster's is
(`KLaunch.safe_of_ctas`); and that the last write of a byte one cluster writes is read off that cluster's program
(`final_of_cluster`).

**The workhorse is one embedding** (`Embeds`): an execution `X'` of fewer events read inside `X` through an injective
event map, its events, orders and layout `X`'s. Every model definition an event's own facts decide transports both
ways; causality, synchronization and execution precedence only forward, from `X'` to `X`, since each is built from
positive steps and negations of events' own facts (`Embeds.Cause`, `Embeds.Before`). So an admitted `X` gives an
admitted `X'` where `X'` keeps every reads-from source and program-order successor of its events (`Embeds.admitted`);
where it keeps program-order predecessors too, what tracks a unit reads backward (`Embeds.TrackedBy_back`).

**The restriction** (`clusterExec`) keeps the initial values and the events acting for cluster `c`. `ShareNothing`
keeps every reads-from source of a kept read and every write overlapping a kept access; a warp's meetings stay in its
cluster. What goes wrong, or is faulty, goes wrong in the cluster of an event it names (`wrong_restrict`,
`faulty_restrict`); a thread stuck is stuck in its cluster (`undefined_restrict`); a stall stalls the cluster of a
thread event not done, its execution of the done events restricted alike (`hangs_restrict`).
-/

namespace Lachesis.KernelProof

open Lachesis Front Function

set_option linter.unusedSectionVars false


/-! ## The embedding -/

variable {Th Cta Clu L F F' : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L]

/-- **`X'` is `X` read on fewer events** (`f` injective): each event `X`'s, renamed (`Event.mapE`); its orders and layout
`X`'s. -/
structure Embeds (X' : Exec (ids Th Cta Clu L) F') (X : Exec (ids Th Cta Clu L) F) (f : F' → F) : Prop where
  inj : Injective f
  ev : ∀ y, X.ev (f y) = (X'.ev y).mapE f
  ro : X'.ro = X.ro
  rf : ∀ w l r, X'.rf w l r ↔ X.rf (f w) l (f r)
  co : ∀ a b, X'.co a b ↔ X.co (f a) (f b)
  sc : ∀ a b, X'.sc a b ↔ X.sc (f a) (f b)
  cta : X'.cta = X.cta
  clu : X'.clu = X.clu
  space : X'.space = X.space
  home : X'.home = X.home
  answer : X'.answer = X.answer

theorem reflGen_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} : Relation.ReflGen r a b → Relation.ReflGen p (f a) (f b)
  | .refl => .refl
  | .single hab => .single (h _ _ hab)

theorem transGen_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.TransGen r a b) : Relation.TransGen p (f a) (f b) :=
  Relation.TransGen.lift f h _ _ hab

namespace Embeds

variable {X' : Exec (ids Th Cta Clu L) F'} {X : Exec (ids Th Cta Clu L) F} {f : F' → F} (hE : Embeds X' X f)
include hE

/-! ### What an event's own facts decide, both ways -/

set_option hygiene false in
/-- A fact `d` of the event at `y`, by every kind of event, read through `Event.mapE`. -/
macro "ev_cases " d:ident : tactic => `(tactic| (simp only [$d:ident, hE.ev]; cases X'.ev y <;> simp [Event.mapE]))

theorem acc (y : F') : X.acc? (f y) = (X'.acc? y).map fun a => ⟨a.1, a.2.mapR f⟩ := by
  unfold Exec.acc?; rw [hE.ev]
  cases X'.ev y with
  | init => rfl
  | own t r k e => cases e <;> simp [Event.mapE, Op.mapR_mapR] <;> (congr 1; funext x; exact x.elim)
  | unit i a => simp [Event.mapE]

theorem fp (y : F') : X.fp (f y) = X'.fp y := by
  unfold Exec.fp; rw [hE.ev]; cases X'.ev y <;> rfl

theorem In (y : F') (l : L) : X.In (f y) l ↔ X'.In y l := by simp [Exec.In, hE.fp]
theorem Overlap (a b : F') : X.Overlap (f a) (f b) ↔ X'.Overlap a b := by simp [Exec.Overlap, hE.In]
theorem SameFp (a b : F') : X.SameFp (f a) (f b) ↔ X'.SameFp a b := by simp [Exec.SameFp, hE.In]
theorem Reads (y : F') : X.Reads (f y) ↔ X'.Reads y := by
  simp only [Exec.Reads, hE.acc]; cases X'.acc? y <;> simp

theorem Writes (y : F') : X.Writes (f y) ↔ X'.Writes y := by
  simp only [Exec.Writes, hE.acc]; rw [hE.ev]
  cases h : X'.ev y <;> cases X'.acc? y <;> simp [Event.mapE]

theorem IsMemOp (y : F') : X.IsMemOp (f y) ↔ X'.IsMemOp y := by simp [Exec.IsMemOp, hE.Reads, hE.Writes]

theorem IsInit (y : F') : X.IsInit (f y) ↔ X'.IsInit y := by ev_cases Exec.IsInit

theorem IsThread (y : F') : X.IsThread (f y) ↔ X'.IsThread y := by ev_cases Exec.IsThread

theorem IsNc (y : F') : X.IsNc (f y) ↔ X'.IsNc y := by ev_cases Exec.IsNc

theorem IsExit (y : F') : X.IsExit (f y) ↔ X'.IsExit y := by ev_cases Exec.IsExit

theorem IsCommitGroup (b : Bool) (y : F') : X.IsCommitGroup b (f y) ↔ X'.IsCommitGroup b y := by
  simp only [Exec.IsCommitGroup, hE.ev]; cases X'.ev y <;> simp [Event.mapE]

theorem IsMemFence (y : F') : X.IsMemFence (f y) ↔ X'.IsMemFence y := by
  simp only [Exec.IsMemFence, hE.ev]
  rcases X'.ev y with _ | ⟨_, _, _, _ | g | _ | _ | _ | _ | _⟩ | _ <;> (try cases g) <;> simp [Event.mapE]

theorem ScFence (y : F') : X.ScFence (f y) ↔ X'.ScFence y := by ev_cases Exec.ScFence

theorem IsMbarInitFence (y : F') : X.IsMbarInitFence (f y) ↔ X'.IsMbarInitFence y := by ev_cases Exec.IsMbarInitFence

theorem IsMbarInit (y : F') : X.IsMbarInit (f y) ↔ X'.IsMbarInit y := by ev_cases Exec.IsMbarInit

theorem IsBodyAccess (y : F') : X.IsBodyAccess (f y) ↔ X'.IsBodyAccess y := by ev_cases Exec.IsBodyAccess

theorem IsSignal (y : F') : X.IsSignal (f y) ↔ X'.IsSignal y := by ev_cases Exec.IsSignal

theorem issueOf (y : F') : X.issueOf (f y) = (X'.issueOf y).map f := by
  unfold Exec.issueOf; rw [hE.ev]; cases X'.ev y <;> rfl

theorem asyncOp (y : F') : X.asyncOp (f y) = X'.asyncOp y := by
  unfold Exec.asyncOp; rw [hE.ev]
  cases X'.ev y with
  | own t r k e => cases e <;> rfl
  | _ => rfl

theorem tcgen05 (y : F') : X.tcgen05 (f y) = X'.tcgen05 y := by
  unfold Exec.tcgen05; rw [hE.ev]
  cases X'.ev y with
  | own t r k e => cases e <;> (try cases ‹Fence›) <;> (try cases ‹AsyncWait›) <;> rfl
  | _ => rfl

theorem startsTcgen05 (y : F') : X.startsTcgen05 (f y) = X'.startsTcgen05 y := by
  unfold Exec.startsTcgen05; rw [hE.ev]
  cases X'.ev y with
  | own t r k e => cases e <;> rfl
  | _ => rfl

theorem tcBeforeFence (y : F') : X.tcBeforeFence (f y) = X'.tcBeforeFence y := by
  unfold Exec.tcBeforeFence; rw [hE.ev]
  cases X'.ev y with
  | own t r k e => cases e <;> (try cases ‹Fence›) <;> rfl
  | _ => rfl

theorem tcAfterFence (y : F') : X.tcAfterFence (f y) = X'.tcAfterFence y := by
  unfold Exec.tcAfterFence; rw [hE.ev]
  cases X'.ev y with
  | own t r k e => cases e <;> (try cases ‹Fence›) <;> rfl
  | _ => rfl

theorem thOf (y : F') : X.thOf (f y) = X'.thOf y := by
  unfold Exec.thOf; rw [hE.ev]
  cases X'.ev y with
  | unit i a => simp only [Event.mapE]; rw [hE.ev]; cases X'.ev i <;> rfl
  | _ => rfl

theorem ctaOf (y : F') : X.ctaOf (f y) = X'.ctaOf y := by
  unfold Exec.ctaOf; rw [hE.ev, hE.thOf]
  cases X'.ev y <;> cases X'.thOf y <;> simp [Event.mapE, hE.space, hE.home, hE.cta]

theorem cluOf (y : F') : X.cluOf (f y) = X'.cluOf y := by simp [Exec.cluOf, hE.ctaOf, hE.clu]

theorem originCta (y : F') : X.originCta (f y) = X'.originCta y := by
  unfold Exec.originCta; rw [hE.ev]; cases h : X'.ev y <;> simp [Event.mapE, ← hE.ctaOf]

theorem rv (y : F') : X.rv (f y) = X'.rv y := by
  simp only [Exec.rv, hE.acc]; cases X'.acc? y <;> simp

theorem upd? (y : F') : X.upd? (f y) = X'.upd? y := by
  simp only [Exec.upd?, hE.acc]; rcases X'.acc? y with _ | ⟨_, _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem obj (y : F') : X.obj (f y) = X'.obj y := by
  simp only [Exec.obj, hE.acc]; cases X'.acc? y <;> simp

theorem blocks (y : F') : X.blocks (f y) = X'.blocks y := by
  simp only [Exec.blocks, hE.acc]; cases X'.acc? y <;> simp

theorem operand? (y : F') : X.operand? (f y) = X'.operand? y := by
  simp only [Exec.operand?, hE.acc]; cases X'.acc? y <;> simp

theorem scope? (y : F') : X.scope? (f y) = X'.scope? y := by
  unfold Exec.scope?; rw [hE.ev, hE.acc]
  cases X'.ev y with
  | own t r k e => cases e with
    | fence g => cases g <;> cases X'.acc? y <;> simp [Event.mapE]
    | _ => cases X'.acc? y <;> simp [Event.mapE]
  | _ => cases X'.acc? y <;> simp [Event.mapE]

theorem scope (y : F') : X.scope (f y) = X'.scope y := by simp [Exec.scope, hE.scope?]
theorem strong (y : F') : X.strong (f y) = X'.strong y := by simp [Exec.strong, hE.scope?]

theorem rel (y : F') : X.rel (f y) = X'.rel y := by
  unfold Exec.rel; rw [hE.ev, hE.acc]
  cases X'.ev y with
  | own t r k e => cases e with
    | fence g => cases g <;> cases X'.acc? y <;> simp [Event.mapE]
    | _ => cases X'.acc? y <;> simp [Event.mapE]
  | _ => cases X'.acc? y <;> simp [Event.mapE]

theorem acq (y : F') : X.acq (f y) = X'.acq y := by
  unfold Exec.acq; rw [hE.ev, hE.acc]
  cases X'.ev y with
  | own t r k e => cases e with
    | fence g => cases g <;> cases X'.acc? y <;> simp [Event.mapE]
    | _ => cases X'.acc? y <;> simp [Event.mapE]
  | _ => cases X'.acc? y <;> simp [Event.mapE]

theorem proxy (y : F') : X.proxy (f y) = X'.proxy y := by
  unfold Exec.proxy; rw [hE.ev]; cases X'.ev y <;> simp [Event.mapE, hE.asyncOp, hE.space]

theorem wv (y : F') : X.wv (f y) = X'.wv y := by
  unfold Exec.wv; rw [hE.ev, hE.acc]
  cases X'.ev y <;> rcases X'.acc? y with _ | ⟨_, _ | _ | _ | _ | _ | _⟩ <;> simp [Event.mapE, hE.rv]

theorem Issued (u i : F') (c : AsyncOp) : X.Issued (f u) (f i) c ↔ X'.Issued u i c := by
  simp [Exec.Issued, hE.issueOf, hE.asyncOp, hE.inj.eq_iff]

theorem SameUnit (a b : F') : X.SameUnit (f a) (f b) ↔ X'.SameUnit a b := by
  simp only [Exec.SameUnit, hE.issueOf]; cases X'.issueOf a <;> cases X'.issueOf b <;> simp [hE.inj.eq_iff]

theorem WriteOnly (y : F') : X.WriteOnly (f y) ↔ X'.WriteOnly y := by simp [Exec.WriteOnly, hE.Writes, hE.Reads]

theorem IsBulk (y : F') : X.IsBulk (f y) ↔ X'.IsBulk y := by
  simp only [Exec.IsBulk, hE.issueOf]; cases X'.issueOf y <;> simp [hE.asyncOp]

theorem mbUpdate (y : F') : X.mbUpdate (f y) ↔ X'.mbUpdate y := by simp [Exec.mbUpdate, hE.upd?]

theorem relaxedQuery (y : F') : X.relaxedQuery (f y) = X'.relaxedQuery y := by
  simp only [Exec.relaxedQuery, hE.acc, hE.acq]; cases X'.acc? y <;> simp

theorem HeadsAcquire (y : F') : X.HeadsAcquire (f y) ↔ X'.HeadsAcquire y := by
  simp only [Exec.HeadsAcquire, hE.acc, hE.relaxedQuery]; cases X'.acc? y <;> simp

theorem po (a b : F') : X.po (f a) (f b) ↔ X'.po a b := by
  simp only [Exec.po, hE.ev]
  cases X'.ev a <;> cases X'.ev b <;> simp [Event.mapE, hE.ro]

theorem SameThread (a b : F') : X.SameThread (f a) (f b) ↔ X'.SameThread a b := by
  simp only [Exec.SameThread, hE.ev]; cases X'.ev a <;> cases X'.ev b <;> simp [Event.mapE]

theorem ScopeIncludes (s : Scope) (a b : F') : X.ScopeIncludes s (f a) (f b) ↔ X'.ScopeIncludes s a b := by
  cases s <;> simp [Exec.ScopeIncludes, hE.ctaOf, hE.cluOf]

theorem MorallyStrong (a b : F') : X.MorallyStrong (f a) (f b) ↔ X'.MorallyStrong a b := by
  simp [Exec.MorallyStrong, hE.SameThread, hE.strong, hE.scope, hE.ScopeIncludes, hE.proxy, hE.IsMemOp, hE.SameFp]

theorem AtomicWith (a b : F') : X.AtomicWith (f a) (f b) ↔ X'.AtomicWith a b := by
  simp [Exec.AtomicWith, hE.MorallyStrong, hE.obj, hE.SameFp]

theorem CausalPo (a b : F') : X.CausalPo (f a) (f b) ↔ X'.CausalPo a b := by
  simp [Exec.CausalPo, hE.po, hE.startsTcgen05, hE.tcgen05, hE.tcBeforeFence, hE.tcAfterFence]

theorem IssueEdge (i a : F') : X.IssueEdge (f i) (f a) ↔ X'.IssueEdge i a := by
  simp [Exec.IssueEdge, hE.IsBodyAccess, hE.issueOf, hE.inj.eq_iff]

theorem Remote (y : F') (l : L) : X.Remote (f y) l ↔ X'.Remote y l := by
  simp [Exec.Remote, hE.IsMemOp, hE.IsInit, hE.In, hE.originCta, hE.space, hE.home]

theorem CancelIn (y : F') (l : L) : X.CancelIn (f y) l ↔ X'.CancelIn y l := by
  unfold Exec.CancelIn Exec.Issued
  rw [hE.In, hE.issueOf]
  refine and_congr_right fun _ => ⟨fun ⟨i, r, hu, ha⟩ => ?_,
    fun ⟨i, r, hu, ha⟩ => ⟨f i, r, by rw [hu]; rfl, by rw [hE.asyncOp]; exact ha⟩⟩
  cases h : X'.issueOf y with
  | none => rw [h] at hu; cases hu
  | some i' => rw [h] at hu; cases hu; exact ⟨i', r, rfl, by rw [← hE.asyncOp]; exact ha⟩

theorem ProxyCovers (g x : F') : X.ProxyCovers (f g) (f x) ↔ X'.ProxyCovers g x := by
  simp only [Exec.ProxyCovers, hE.ev, hE.In, hE.cluOf, hE.ctaOf, ← hE.space, ← hE.home, ← hE.clu]
  rcases X'.ev g with _ | ⟨_, _, _, _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _⟩ | _ <;> simp [Event.mapE]

theorem RelPattern (x w : F') : X.RelPattern (f x) (f w) ↔ X'.RelPattern x w := by
  simp only [Exec.RelPattern, hE.Writes, hE.rel, hE.inj.eq_iff, hE.strong, hE.po, hE.IsMemFence, hE.SameFp,
    hE.issueOf]
  cases X'.issueOf w <;> simp [hE.po, hE.asyncOp]

theorem AcqPattern (r y : F') : X.AcqPattern (f r) (f y) ↔ X'.AcqPattern r y := by
  simp [Exec.AcqPattern, hE.HeadsAcquire, hE.acq, hE.inj.eq_iff, hE.strong, hE.po, hE.IsMemFence, hE.SameFp]

theorem returns {src : F → L → Prop} {src' : F' → L → Prop} (hsrc : ∀ w l, src w l → ∃ w', f w' = w)
    (hs : ∀ w l, src' w l ↔ src (f w) l) {fp : List L} {v : Val} (h : X.Returns src fp v) : X'.Returns src' fp v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ⟨w, l, hw, ho⟩ => ?_, fun ho => ?_⟩
  · obtain ⟨w, l, hw, ho, rfl⟩ := h1 ⟨f w, l, (hs ..).1 hw, by rwa [hE.wv]⟩
    obtain ⟨w', rfl⟩ := hsrc _ _ hw
    exact ⟨w', l, (hs ..).2 hw, by rwa [← hE.wv], hE.wv w'⟩
  · obtain ⟨hn, hp⟩ := h2 fun w l hw => by
      obtain ⟨w', rfl⟩ := hsrc _ _ hw; rw [hE.wv]; exact ho w' l ((hs ..).2 hw)
    refine ⟨?_, fun w l i j x hw hi hj hx => ?_⟩
    · obtain ⟨n, hvn, hnb⟩ := hn; exact ⟨n, hvn, by rw [hE.space]; exact hnb⟩
    · rw [hE.space]; exact hp (f w) l i j x ((hs ..).1 hw) hi (by rwa [hE.fp]) (by rwa [hE.wv, ← hE.space])

/-! ### Causality, synchronization and time, forward -/

theorem Hop {w r : F'} (h : X'.Hop w r) : X.Hop (f w) (f r) :=
  ⟨let ⟨l, hl⟩ := h.1; ⟨l, (hE.rf ..).1 hl⟩, (hE.MorallyStrong ..).2 h.2⟩

theorem Obs {w r : F'} (h : X'.Obs w r) : X.Obs (f w) (f r) := by
  rcases h with h | ⟨h, hm⟩
  · exact .inl (transGen_lift f (fun _ _ => hE.Hop) h)
  · refine .inr ⟨transGen_lift f (fun _ _ h => ?_) h, (hE.MorallyStrong ..).2 hm⟩
    obtain ⟨⟨l, hl⟩, ha⟩ := h; exact ⟨⟨l, (hE.rf ..).1 hl⟩, (hE.AtomicWith ..).2 ha⟩

theorem NewerGroups {bl : Bool} : ∀ {k : Nat} {c b : F'}, X'.NewerGroups bl c b k → X.NewerGroups bl (f c) (f b) k
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨c', h1, h2, h3, h4⟩ =>
    ⟨f c', (hE.po ..).2 h1, (hE.po ..).2 h2, (hE.IsCommitGroup ..).2 h3, NewerGroups h4⟩

variable (hpo : ∀ a b, X.po (f a) b → ∃ b', f b' = b)
include hpo

theorem GroupComplete {bl : Bool} {j b : F'} {k : Nat} (h : X'.GroupComplete bl j b k) :
    X.GroupComplete bl (f j) (f b) k := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  refine ⟨f c, (hE.po ..).2 h1, (hE.po ..).2 h2, (hE.IsCommitGroup ..).2 h3, fun c' hc hc' => ?_, hE.NewerGroups h5⟩
  obtain ⟨c', rfl⟩ := hpo _ _ hc
  rw [hE.IsCommitGroup]; exact h4 c' ((hE.po ..).1 hc) ((hE.po ..).1 hc')

theorem TrackedByArm {a j b : F'} {c : AsyncOp} (h : X'.TrackedByArm a j c b) : X.TrackedByArm (f a) (f j) c (f b) := by
  unfold Exec.TrackedByArm at h ⊢; rw [hE.ev]
  rcases hb : X'.ev b with _ | ⟨_, _, _, _ | _ | _ | _ | (_ | _ | _ | _) | _ | _⟩ | ⟨i, s⟩ <;> rw [hb] at h <;>
    simp only [Event.mapE] at h ⊢
  · exact ⟨(hE.po ..).2 h.1, h.2.1, hE.GroupComplete hpo h.2.2⟩
  · exact ⟨(hE.po ..).2 h.1, h.2.1, hE.GroupComplete hpo h.2.2.1, by rw [hE.operand?]; exact h.2.2.2⟩
  · exact ⟨(hE.po ..).2 h.1, h.2⟩
  · exact ⟨(hE.po ..).2 h.1, h.2⟩
  · simpa [hE.po, hE.asyncOp] using h

theorem TrackedBy {a b : F'} (h : X'.TrackedBy a b) : X.TrackedBy (f a) (f b) :=
  let ⟨ha, j, c, hi, ht⟩ := h; ⟨(hE.IsBodyAccess a).2 ha, f j, c, (hE.Issued ..).2 hi, hE.TrackedByArm hpo ht⟩

theorem CompletedBy {a s : F'} (h : X'.CompletedBy a s) : X.CompletedBy (f a) (f s) := by
  refine ⟨(hE.IsBodyAccess a).2 h.1, h.2.imp (fun h => ⟨(hE.SameUnit ..).2 h.1, (hE.IsSignal s).2 h.2⟩) (hE.TrackedBy hpo)⟩

theorem Pipe {x y : F'} (h : X'.Pipe x y) : X.Pipe (f x) (f y) := by
  obtain ⟨hx, hy, i, j, a, b, hi, hj, hp, hpp⟩ := h
  exact ⟨(hE.IsBodyAccess x).2 hx, (hE.IsBodyAccess y).2 hy, f i, f j, a, b, (hE.Issued ..).2 hi, (hE.Issued ..).2 hj,
    (hE.po ..).2 hp, by rwa [hE.operand?, hE.operand?]⟩

theorem Sync {x y : F'} (h : X'.Sync x y) : X.Sync (f x) (f y) := by
  obtain ⟨h1, hm, hne⟩ := h
  refine ⟨h1.imp (hE.sc ..).1 fun ⟨w, r, hw, ho, hr⟩ => ⟨f w, f r, (hE.RelPattern ..).2 hw, hE.Obs ho,
    (hE.AcqPattern ..).2 hr⟩, (hE.MorallyStrong ..).2 hm, hE.inj.ne hne⟩

theorem BasePath {x y : F'} (h : X'.BasePath x y) : X.BasePath (f x) (f y) :=
  transGen_lift f (fun _ _ h => h.imp (hE.CausalPo ..).2 fun h => h.imp (fun h => ⟨hE.Sync hpo h.1, by
    rw [hE.IsMbarInitFence]; exact h.2⟩) (hE.Pipe hpo)) h

theorem CarriedBy {x s : F'} (h : X'.CarriedBy x s) : X.CarriedBy (f x) (f s) :=
  h.imp (hE.CompletedBy hpo) fun ⟨hi, g, hg, hf, hs⟩ =>
    ⟨(hE.IsMbarInit x).2 hi, f g, (hE.po ..).2 hg, (hE.IsMbarInitFence g).2 hf, hE.Sync hpo hs⟩

theorem BaseCause {x y : F'} (h : X'.BaseCause x y) : X.BaseCause (f x) (f y) :=
  let ⟨s, i, h1, h2, h3⟩ := h
  ⟨f s, f i, reflGen_lift f (fun _ _ => hE.CarriedBy hpo) h1, reflGen_lift f (fun _ _ => (hE.IssueEdge ..).2) h2,
    reflGen_lift f (fun _ _ => hE.BasePath hpo) h3⟩

theorem Fenced {x y : F'} (h : X'.Fenced x y) : X.Fenced (f x) (f y) := by
  obtain ⟨g, ⟨hp, hc⟩, h1, h2⟩ := h
  refine ⟨f g, ⟨by rwa [hE.proxy, hE.proxy], hc.imp (hE.ProxyCovers ..).2 fun h => ⟨(hE.IsBulk x).2 h.1,
    hE.CompletedBy hpo h.2⟩⟩, hE.BaseCause hpo h1, hE.BaseCause hpo h2⟩

theorem ProxyPreserved {x y : F'} (h : X'.ProxyPreserved x y) : X.ProxyPreserved (f x) (f y) :=
  ⟨hE.inj.ne h.1, h.2.imp (fun h => ⟨hE.BaseCause hpo h.1, by rw [hE.proxy, hE.proxy]; exact h.2.1, by
    rw [hE.proxy, hE.ctaOf, hE.ctaOf]; exact h.2.2⟩) (hE.Fenced hpo)⟩

theorem MbarInitSignal {x s : F'} (h : X'.MbarInitSignal x s) : X.MbarInitSignal (f x) (f s) := by
  obtain ⟨hi, hs, hf, h⟩ := h
  refine ⟨(hE.IsMbarInit x).2 hi, (hE.IsSignal s).2 hs, (hE.SameFp ..).2 hf, h.imp (fun ⟨i, hi, hc⟩ => ⟨f i, ?_,
    hE.BaseCause hpo hc⟩) fun ⟨a, ha, hc⟩ => ⟨f a, hE.CompletedBy hpo ha, hE.BaseCause hpo hc⟩⟩
  rw [hE.issueOf, hi]; rfl

theorem Cause {x y : F'} (h : X'.Cause x y) : X.Cause (f x) (f y) :=
  h.imp (hE.ProxyPreserved hpo) fun h => h.imp (fun ⟨z, ho, hq, hp⟩ => ⟨f z, hE.Obs ho,
    by rw [hE.relaxedQuery]; exact hq, hE.ProxyPreserved hpo hp⟩)
    (hE.MbarInitSignal hpo)

theorem Enables {a b : F'} (h : X'.Enables a b) : X.Enables (f a) (f b) := by
  refine h.imp (fun ⟨hw, hp, h⟩ => ⟨?_, (hE.po ..).2 hp, ?_⟩) fun h => h.imp (fun h => by rw [hE.issueOf, h]; rfl)
    fun h => ⟨hE.CompletedBy hpo h.1, by rw [hE.Reads, hE.Writes]; exact h.2⟩
  · exact hw.imp (by rw [hE.blocks]; exact id) fun ⟨ht, x, hx⟩ => ⟨(hE.IsThread a).2 ht, f x, hE.TrackedBy hpo hx⟩
  · refine h.imp (by rw [hE.acq]; exact id) fun ⟨he, h⟩ => ⟨?_, by rwa [hE.Reads, hE.WriteOnly, hE.strong]⟩
    exact he.imp (hE.Writes b).2 fun h => h.imp (by rw [hE.obj]; exact id) fun h => h.imp
      (fun ⟨u, hu⟩ => ⟨f u, by rw [hE.issueOf, hu]; rfl⟩) (hE.IsExit b).2

theorem Before {x y : F'} (h : X'.Before x y) : X.Before (f x) (f y) :=
  transGen_lift f (fun _ _ h => h.imp (hE.Enables hpo) fun ⟨h1, h2, ⟨l, hl⟩, h3⟩ =>
    ⟨by rwa [hE.obj, hE.blocks], (hE.Reads _).2 h2, ⟨l, (hE.rf ..).1 hl⟩, by rwa [hE.IsInit]⟩) h

theorem BaseOrBefore {x y : F'} (h : X'.BaseOrBefore x y) : X.BaseOrBefore (f x) (f y) :=
  h.imp (hE.BaseCause hpo) (hE.Before hpo)

theorem InLifetime {c : Cta} {y : F'} (h : X'.InLifetime c y) : X.InLifetime c (f y) :=
  ⟨let ⟨o, h1, h2, h3⟩ := h.1; ⟨f o, (hE.IsThread o).2 h1, by rw [hE.ctaOf]; exact h2, hE.BaseOrBefore hpo h3⟩,
    let ⟨e, h1, h2, h3⟩ := h.2; ⟨f e, (hE.IsExit e).2 h1, by rw [hE.ctaOf]; exact h2, hE.BaseOrBefore hpo h3⟩⟩

omit hpo in
theorem Com {a b : F'} (h : X'.Com a b) : X.Com (f a) (f b) := by
  refine h.imp (fun ⟨l, hl⟩ => ⟨l, (hE.rf ..).1 hl⟩) fun h => h.imp (fun ⟨h1, h2, h3⟩ => ⟨(hE.Writes a).2 h1,
    (hE.Writes b).2 h2, (hE.co ..).1 h3⟩) fun ⟨w, l, h1, h2, h3, h4, h5⟩ => ⟨f w, l, (hE.rf ..).1 h1, (hE.In ..).2 h2,
      (hE.Writes b).2 h3, hE.inj.ne h4, (hE.co ..).1 h5⟩

omit hpo in
theorem Dep {a b : F'} (h : X'.Dep a b) : X.Dep (f a) (f b) := by
  simp only [Exec.Dep, hE.ev, hE.Reads, hE.rf] at h ⊢
  rcases h with ⟨i, fp, h⟩ | ⟨hr, i, d, s, t, fp, w, n, hi, h⟩ | h
  · exact .inl ⟨f i, fp, by rw [h]; rfl⟩
  · exact .inr (.inl ⟨hr, f i, d, s, t, fp, w, n, (hE.Issued ..).2 hi, by rw [h]; rfl⟩)
  · exact .inr (.inr h)

omit hpo in
/-- **An admitted execution read on events keeping their reads-from sources and program-order successors is
admitted**: every axiom's positive parts are read forward (`Cause`, `Before`, `BasePath`, `Dep`, `Com`), its universal
parts on fewer events. -/
theorem admitted (hrf : ∀ w l r, X.rf w l (f r) → ∃ w', f w' = w) (hpo : ∀ a b, X.po (f a) b → ∃ b', f b' = b)
    (h : X.Admitted) : X'.Admitted where
  wf := {
    rf_wf := fun w l r hr => by
      have := h.wf.rf_wf _ _ _ ((hE.rf ..).1 hr); rwa [hE.Writes, hE.Reads, hE.In, hE.In] at this
    rf_total := fun r l hr hi hl => by
      obtain ⟨w, hw⟩ := h.wf.rf_total (f r) l ((hE.Reads r).2 hr) (by rwa [hE.IsInit]) ((hE.In ..).2 hl)
      obtain ⟨w', rfl⟩ := hrf _ _ _ hw
      exact ⟨w', (hE.rf ..).2 hw⟩
    rf_unique := fun w w' l r h1 h2 => hE.inj (h.wf.rf_unique _ _ _ _ ((hE.rf ..).1 h1) ((hE.rf ..).1 h2))
    rv_wf := fun r hr hi => by
      have := h.wf.rv_wf (f r) ((hE.Reads r).2 hr) (by rwa [hE.IsInit])
      rw [hE.fp, hE.rv] at this
      exact hE.returns (fun w l hw => hrf w l r hw) (fun w l => hE.rf w l r) this
    co_wf := fun a b hc => by
      have := h.wf.co_wf _ _ ((hE.co ..).1 hc); rwa [hE.Writes, hE.Writes, hE.Overlap] at this
    co_irrefl := fun a ha => h.wf.co_irrefl _ ((hE.co ..).1 ha)
    co_trans := fun a b c h1 h2 ho =>
      (hE.co ..).2 (h.wf.co_trans _ _ _ ((hE.co ..).1 h1) ((hE.co ..).1 h2) ((hE.Overlap ..).2 ho))
    co_total := fun a b ha hb ho hne => by
      simpa only [hE.co] using h.wf.co_total _ _ ((hE.Writes a).2 ha) ((hE.Writes b).2 hb) ((hE.Overlap ..).2 ho)
        (hE.inj.ne hne)
    co_init := fun a b hi ha hb ho hne => (hE.co ..).2 (h.wf.co_init _ _ ((hE.IsInit a).2 hi) ((hE.Writes a).2 ha)
      ((hE.Writes b).2 hb) ((hE.Overlap ..).2 ho) (hE.inj.ne hne))
    sc_wf := fun a b hs => by
      have := h.wf.sc_wf _ _ ((hE.sc ..).1 hs); rwa [hE.ScFence, hE.ScFence] at this
    sc_total := fun a b ha hb hm hne => by
      simpa only [hE.sc] using h.wf.sc_total _ _ ((hE.ScFence a).2 ha) ((hE.ScFence b).2 hb)
        ((hE.MorallyStrong ..).2 hm) (hE.inj.ne hne) }
  noThinAir := fun w hw hi hc => h.noThinAir (f w) ((hE.Writes w).2 hw) (by rwa [hE.IsInit])
    (transGen_lift f (fun _ _ => hE.Dep) hc)
  waitsSatisfied := fun r a ha hb => by
    have := h.waitsSatisfied (f r) ⟨a.1, a.2.mapR f⟩ (by rw [hE.acc]; simp_all) (by simpa using hb)
    simpa using this
  cohCause := fun a b ha hb hc hca => h.cohCause (f a) (f b) (by rwa [hE.IsNc]) (by rwa [hE.IsNc]) (hE.Com hc)
    (hE.Cause hpo hca)
  baseAcyclic := fun x hx hp => h.baseAcyclic (f x) (by rwa [hE.IsInit]) (hE.BasePath hpo hp)
  time := ⟨fun x hx => h.time.1 (f x) (hE.Before hpo hx), fun w l r hr hi hb =>
    h.time.2 _ _ _ ((hE.rf ..).1 hr) (by rwa [hE.IsInit]) (hE.Before hpo hb)⟩
  atomicity := fun w l r hr hrd hwr => by
    obtain ⟨h1, h2⟩ := h.atomicity _ _ _ ((hE.rf ..).1 hr) ((hE.Reads r).2 hrd) ((hE.Writes r).2 hwr)
    refine ⟨(hE.co ..).2 h1, fun w' hw' hl h1' h2' ha hc => h2 (f w') ((hE.Writes w').2 hw') ((hE.In ..).2 hl)
      (hE.inj.ne h1') (hE.inj.ne h2') ((hE.AtomicWith ..).2 ha) ?_⟩
    simpa only [hE.co] using hc
  singleCopy := fun r w w' l l' ha h1 h2 hl hc => h.singleCopy (f r) (f w) (f w') l l' ((hE.AtomicWith ..).2 ha)
    ((hE.rf ..).1 h1) ((hE.rf ..).1 h2) ((hE.In ..).2 hl) ((hE.co ..).1 hc)
  scPerLoc := fun l S hS hm x hx => by
    refine h.scPerLoc l (fun e => ∃ y, f y = e ∧ S y) (fun a ⟨y, hy, hs⟩ => ?_) (fun a b ⟨y, hy, hs⟩ ⟨y', hy', hs'⟩ hne => ?_)
      (f x) (transGen_lift f (fun a b ⟨ha, hb, h⟩ => ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩, h.imp (hE.po ..).2 hE.Com⟩) hx)
    · subst hy; rw [hE.IsMemOp, hE.IsInit, hE.In]; exact hS y hs
    · subst hy hy'; exact (hE.MorallyStrong ..).2 (hm y y' hs hs' fun h => hne (h ▸ rfl))

end Embeds

namespace Embeds

variable {X' : Exec (ids Th Cta Clu L) F'} {X : Exec (ids Th Cta Clu L) F} {f : F' → F} (hE : Embeds X' X f)
  (hpo : ∀ a b, X.po a (f b) → ∃ a', f a' = a)
include hE hpo

/-! ### What tracks a unit, backward, on events keeping their program-order predecessors -/

theorem NewerGroups_back {bl : Bool} : ∀ {k : Nat} {c b : F'}, X.NewerGroups bl (f c) (f b) k → X'.NewerGroups bl c b k
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨c', h1, h2, h3, h4⟩ => by
    obtain ⟨c', rfl⟩ := hpo _ _ h2
    exact ⟨c', (hE.po ..).1 h1, (hE.po ..).1 h2, (hE.IsCommitGroup ..).1 h3, NewerGroups_back h4⟩

theorem GroupComplete_back {bl : Bool} {j b : F'} {k : Nat} (h : X.GroupComplete bl (f j) (f b) k) :
    X'.GroupComplete bl j b k := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c, rfl⟩ := hpo _ _ h2
  exact ⟨c, (hE.po ..).1 h1, (hE.po ..).1 h2, (hE.IsCommitGroup ..).1 h3, fun c' hc hc' => by
    rw [← hE.IsCommitGroup]; exact h4 _ ((hE.po ..).2 hc) ((hE.po ..).2 hc'), hE.NewerGroups_back hpo h5⟩

theorem TrackedBy_back {a b : F'} (h : X.TrackedBy (f a) (f b)) : X'.TrackedBy a b := by
  obtain ⟨ha, j, c, hi, ht⟩ := h
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 ((hE.issueOf a).symm.trans hi.1)
  refine ⟨(hE.IsBodyAccess a).1 ha, j, c, (hE.Issued ..).1 hi, ?_⟩
  unfold Exec.TrackedByArm at ht ⊢; rw [hE.ev] at ht
  rcases hb : X'.ev b with _ | ⟨_, _, _, _ | _ | _ | _ | (_ | _ | _ | _) | _ | _⟩ | ⟨i, s⟩ <;> rw [hb] at ht <;>
    simp only [Event.mapE] at ht ⊢
  · exact ⟨(hE.po ..).1 ht.1, ht.2.1, hE.GroupComplete_back hpo ht.2.2⟩
  · exact ⟨(hE.po ..).1 ht.1, ht.2.1, hE.GroupComplete_back hpo ht.2.2.1, by rw [← hE.operand?]; exact ht.2.2.2⟩
  · exact ⟨(hE.po ..).1 ht.1, ht.2⟩
  · exact ⟨(hE.po ..).1 ht.1, ht.2⟩
  · simpa [hE.po, hE.asyncOp] using ht

end Embeds

/-! ### Reading an execution on fewer events -/

/-- `X` read on the events `f` names, each of `X`'s events there one `Event.mapE f` takes some event to (`h`): each
event that one, its orders and layout `X`'s. -/
noncomputable def pull (X : Exec (ids Th Cta Clu L) F) (f : F' → F) (h : ∀ y, ∃ e, Event.mapE f e = X.ev (f y)) :
    Exec (ids Th Cta Clu L) F' where
  ev y := (h y).choose
  ro := X.ro
  rf w l r := X.rf (f w) l (f r)
  co a b := X.co (f a) (f b)
  sc a b := X.sc (f a) (f b)
  cta := X.cta
  clu := X.clu
  space := X.space
  home := X.home
  answer := X.answer

theorem embeds_pull {X : Exec (ids Th Cta Clu L) F} {f : F' → F} (hf : Injective f)
    (h : ∀ y, ∃ e, Event.mapE f e = X.ev (f y)) : Embeds (pull X f h) X f :=
  ⟨hf, fun y => (h y).choose_spec.symm, rfl, fun _ _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem Op.exists_mapR {R R' : Type} {g : R' → R} (o : Op R .unit) (h : ∀ s, o = .copy s → ∃ s', g s' = s) :
    ∃ o' : Op R' .unit, o'.mapR g = o := by
  cases o with
  | copy s => obtain ⟨s', rfl⟩ := h s rfl; exact ⟨.copy s', rfl⟩
  | read a b v => exact ⟨.read a b v, rfl⟩
  | write a n => exact ⟨.write a n, rfl⟩
  | rmw a u b v => exact ⟨.rmw a u b v, rfl⟩

theorem Op.mapR_injective {R R' : Type} {p : Perf} {g : R → R'} (hg : Injective g) :
    Injective fun o : Op R p => o.mapR g := by
  intro a b h; cases a <;> cases b <;> simp_all [Op.mapR, hg.eq_iff]

theorem Event.mapE_injective {f : F' → F} (hf : Injective f) :
    Injective (Event.mapE (I := ids Th Cta Clu L) f) := by
  intro a b h
  cases a <;> cases b <;> simp only [Event.mapE, Event.init.injEq, Event.own.injEq, Event.unit.injEq,
    reduceCtorEq] at h ⊢
  · exact h
  · exact h
  · obtain ⟨h1, h2⟩ := h
    simp only [Access.mk.injEq] at h2
    exact ⟨hf h1, by cases ‹Access _ _ _›; cases ‹Access _ _ _›; simp_all [Op.mapR_injective hf |>.eq_iff]⟩

/-- An event of an execution of events `D`, which an embedding reads on events `Q`, is read on the events `Q` in `D`. -/
theorem Event.pullback {E : Type} {D Q : E → Prop} {e : Event (ids Th Cta Clu L) {e // D e}}
    {e' : Event (ids Th Cta Clu L) {e // Q e}} (h : e.mapE Subtype.val = e'.mapE Subtype.val) :
    ∃ y : Event (ids Th Cta Clu L) {y : {e // Q e} // D y.1}, y.mapE (fun y => ⟨y.1.1, y.2⟩) = e := by
  cases e <;> cases e' <;> simp only [Event.mapE, reduceCtorEq, Event.unit.injEq, Access.mk.injEq] at h
  · exact ⟨.init _ _, rfl⟩
  · exact ⟨.own _ _ _ _, rfl⟩
  · rename_i i a i' a'
    obtain ⟨hi, -, ho⟩ := h
    obtain ⟨o, hoa⟩ := Op.exists_mapR (g := fun y : {y : {e // Q e} // D y.1} => (⟨y.1.1, y.2⟩ : {e // D e})) a.op
      fun s hs => by
        rw [hs] at ho
        cases ho' : a'.op with
        | copy s' => rw [ho'] at ho; simp only [Op.mapR, Op.copy.injEq] at ho; exact ⟨⟨s', ho ▸ s.2⟩, Subtype.ext ho.symm⟩
        | _ => rw [ho'] at ho; simp [Op.mapR] at ho
    exact ⟨.unit ⟨i', hi ▸ i.2⟩ ⟨a.fp, o⟩, by simp [Event.mapE, hoa, Subtype.ext_iff, hi]⟩

/-- The thread on whose behalf an event acts, read off its place (`Exec.thOf`, `Exec.originCta`). -/
theorem originCta_of_thOf {I : Ids} {E : Type} {G : Exec I E} {e : E} {t : I.Th} (h : G.thOf e = some t) :
    G.originCta e = G.cta t := by
  unfold Exec.thOf at h; unfold Exec.originCta
  cases he : G.ev e with
  | init => simp [he] at h
  | own t' r k x => simp only [he, Option.some.injEq] at h; subst h; simp [Exec.ctaOf, Exec.thOf, he]
  | unit i a =>
    simp only [he] at h ⊢
    cases hi : G.ev i with
    | own t' r k x => simp only [hi, Option.some.injEq] at h; subst h; simp [Exec.ctaOf, Exec.thOf, hi]
    | _ => simp [hi] at h

/-! ## One cluster's program -/

variable {R E : Type} [DecidableEq R]

/-- **One cluster's program**: `P` with the other clusters' threads given no code, so exited from the start. -/
def restrict (P : Prog Th Cta Clu L R) (c : Clu) : Prog Th Cta Clu L R :=
  { P with env := fun t => if P.clu (P.cta t) = c then P.env t else { P.env t with code := [] } }

/-- Cluster `c`'s runs: its threads', the others' none. -/
def cluRuns (P : Prog Th Cta Clu L R) (c : Clu) (runs : Th → List (StepOut L)) (t : Th) : List (StepOut L) :=
  if P.clu (P.cta t) = c then runs t else []

/-- Among the events `S`, a non-initial write and a non-initial memory operation it overlaps act for one cluster. -/
def Separated {I : Ids} {F : Type} (G : Exec I F) (S : F → Prop) : Prop :=
  ∀ a b, S a → S b → ¬G.IsInit a → ¬G.IsInit b → G.Writes a → G.IsMemOp b → G.Overlap a b →
    G.clu (G.originCta a) = G.clu (G.originCta b)

/-- **The clusters share nothing written**: in an admitted execution of runs of the threads, and among the events done
and the waits of a stall whose done events have an admitted execution, a non-initial write and a non-initial memory
operation it overlaps act for one cluster; two meetings at one location are one cluster's. Separation is asked of
admitted executions, not of every execution of the runs: a thread step leaves a loaded value free, and so the address
a kernel computes from a loaded parameter (no such premise holds of t04's runs). -/
def ShareNothing (P : Prog Th Cta Clu L R) : Prop :=
  ∀ runs, P.Runs runs →
    (∀ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G → G.Admitted → Separated G fun _ => True) ∧
    (∀ (E : Type) (G : Exec (ids Th Cta Clu L) E) (D : E → Prop) (H : Exec (ids Th Cta Clu L) {e // D e}),
      P.Executes runs G → G.HangAt D → G.RestrictsTo D H → H.Admitted → Separated G fun e => D e ∨ G.WaitsAt D e) ∧
    ∀ t i k j l o x t' i' k' j' o' x', ownAt runs t i k j = some (.meet l o x) →
      ownAt runs t' i' k' j' = some (.meet l o' x') → P.clu (P.cta t) = P.clu (P.cta t')

/-- An event cluster `c`'s execution keeps: an initial value, or an event acting for one of `c`'s CTAs. -/
def InClu {I : Ids} {F : Type} (G : Exec I F) (c : I.Clu) (e : F) : Prop := G.IsInit e ∨ G.clu (G.originCta e) = c

theorem ownAt_cluRuns {P : Prog Th Cta Clu L R} {c : Clu} {runs : Th → List (StepOut L)} {t : Th} {i k j : Nat}
    {x : Ev L} (h : ownAt (cluRuns P c runs) t i k j = some x) : P.clu (P.cta t) = c ∧ ownAt runs t i k j = some x := by
  by_cases ht : P.clu (P.cta t) = c <;> simp_all [cluRuns, ownAt]

/-! ### Kept events -/

section Kept
variable {I : Ids} {F : Type} {G : Exec I F} {c : I.Clu} {a b : F}

theorem not_init_of_acc (h : (G.acc? a).isSome) : ¬G.IsInit a := fun ⟨l, v, he⟩ => by simp [Exec.acc?, he] at h

theorem not_init_of_reads (h : G.Reads a) : ¬G.IsInit a :=
  not_init_of_acc (by simp only [Exec.Reads] at h; cases h' : G.acc? a <;> simp_all)

theorem not_init_of_thread (h : G.IsThread a) : ¬G.IsInit a := fun ⟨l, v, he⟩ => by
  obtain ⟨t, r, k, x, h⟩ := h; rw [h] at he; cases he

theorem isMemOp_of_acc {x : Σ p, Op F p} (h : G.acc? a = some x) : G.IsMemOp a := by
  have hw : G.Writes a ↔ x.2.writes := by unfold Exec.Writes; split <;> simp_all [Exec.acc?]
  obtain ⟨p, o⟩ := x
  cases o <;> simp_all [Exec.IsMemOp, Exec.Reads, Op.reads, Op.writes]

theorem _root_.Lachesis.Exec.Overlap.symm (h : G.Overlap a b) : G.Overlap b a := let ⟨l, h1, h2⟩ := h; ⟨l, h2, h1⟩

/-- Two events of one thread act for one CTA. -/
theorem InClu.po (hp : G.po a b) : InClu G c a ↔ InClu G c b := by
  obtain ⟨t, r, r', k, k', x, y, ha, hb, -⟩ := hp
  have h1 : G.originCta a = G.cta t := originCta_of_thOf (G := G) (by simp [Exec.thOf, ha])
  have h2 : G.originCta b = G.cta t := originCta_of_thOf (G := G) (by simp [Exec.thOf, hb])
  simp only [InClu, Exec.IsInit, ha, hb, reduceCtorEq, exists_false, false_or, h1, h2]

/-- A cluster's events keep their program-order successors and predecessors. -/
theorem InClu.po_succ : ∀ (a : {e // InClu G c e}) b, G.po a.1 b → ∃ b' : {e // InClu G c e}, b'.1 = b :=
  fun a _ hp => ⟨⟨_, (InClu.po hp).1 a.2⟩, rfl⟩

theorem InClu.po_pred : ∀ a (b : {e // InClu G c e}), G.po a b.1 → ∃ a' : {e // InClu G c e}, a'.1 = a :=
  fun _ b hp => ⟨⟨_, (InClu.po hp).2 b.2⟩, rfl⟩

/-- **What `Separated` keeps**: a non-initial write and a memory operation it overlaps, among the events `S`, are
kept together. -/
theorem InClu.sep {S : F → Prop} (hs : Separated G S) (ha : S a) (hb : S b) (hia : ¬G.IsInit a)
    (hw : G.Writes a ∧ G.IsMemOp b ∨ G.Writes b ∧ G.IsMemOp a) (ho : G.Overlap a b) (h : InClu G c a) :
    InClu G c b := by
  by_cases hib : G.IsInit b
  · exact .inl hib
  rcases h with h | h
  · exact absurd h hia
  · right; rw [← h]
    rcases hw with ⟨hw, hm⟩ | ⟨hw, hm⟩
    · exact (hs a b ha hb hia hib hw hm ho).symm
    · exact hs b a hb ha hib hia hw hm ho.symm

/-- A reads-from source of a kept read is kept. -/
theorem InClu.rf {S : F → Prop} (hs : Separated G S) (hwf : G.WF) {w : F} {l : I.Loc} {r : F} (hS : S w ∧ S r)
    (hrf : G.rf w l r) (h : InClu G c r) : InClu G c w := by
  obtain ⟨hw, hr, hl, hl'⟩ := hwf.rf_wf _ _ _ hrf
  exact h.sep hs hS.2 hS.1 (not_init_of_reads hr) (.inr ⟨hw, .inl hr⟩) ⟨l, hl', hl⟩

end Kept

section
variable {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}

/-- An event's thread is its name's. -/
theorem thOf_name {name : E → Name Th L} (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) (e : E) :
    G.thOf e = match name e with | .init _ => none | .own t .. => some t | .unit t .. => some t := by
  cases hg : G.ev e with
  | init l v =>
    have := hn e; rw [hg] at this
    cases hne : name e <;> rw [hne] at this <;>
      simp [Prog.evAt, Event.mapE, Option.map_eq_some_iff, Option.bind_eq_some_iff] at this
    simp [Exec.thOf, hg]
  | own t r k x =>
    obtain ⟨n, j, rfl, hne, -⟩ := Prog.own_name hn hg
    simp [Exec.thOf, hg, hne]
  | unit i b =>
    obtain ⟨t, n, u, j, r, b0, hne, hr, hb, hi, -⟩ := Prog.unit_name hn hg
    have h := hn i; rw [hi] at h
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h
    simp [Exec.thOf, hg, hne, Prog.ev_own hn hi hx]

theorem InClu.th (hx : P.Executes runs G) {c : Clu} {e : E} (h : InClu G c e) {t : Th} (ht : G.thOf e = some t) :
    P.clu (P.cta t) = c := by
  obtain ⟨-, -, -, -, -, hcta, hclu, -⟩ := hx
  rcases h with ⟨l, v, h⟩ | h
  · simp [Exec.thOf, h] at ht
  · rwa [originCta_of_thOf ht, hcta, hclu] at h

theorem InClu.of_th (hx : P.Executes runs G) {c : Clu} {e : E} {t : Th} (ht : G.thOf e = some t)
    (hc : P.clu (P.cta t) = c) : InClu G c e := by
  obtain ⟨-, -, -, -, -, hcta, hclu, -⟩ := hx
  exact .inr (by rw [originCta_of_thOf ht, hcta, hclu]; exact hc)

/-- An event cluster `c`'s execution keeps names only events it keeps. -/
theorem InClu.pre (hx : P.Executes runs G) {c : Clu} (y : {e // InClu G c e}) :
    ∃ e : Event (ids Th Cta Clu L) {e // InClu G c e}, e.mapE Subtype.val = G.ev y.1 := by
  obtain ⟨name, -, -, hn, -⟩ := id hx
  cases hg : G.ev y.1 with
  | init l v => exact ⟨.init l v, rfl⟩
  | own t r k x => exact ⟨.own t r k x, rfl⟩
  | unit i b =>
    obtain ⟨t, n, u, j, r, b0, hne, hr, hb, hi, hb'⟩ := Prog.unit_name hn hg
    have hc := y.2.th hx (t := t) (by rw [thOf_name hn, hne])
    obtain ⟨o', ho'⟩ := Op.exists_mapR (g := Subtype.val (p := InClu G c)) b.op fun s hs => ⟨⟨s, by
      have h2 := congrArg Access.op hb'
      simp only [hs] at h2
      cases hb0 : b0.op <;> rw [hb0] at h2 <;> simp only [Op.mapR, reduceCtorEq, Op.copy.injEq] at h2
      exact InClu.of_th hx (by rw [thOf_name hn, h2]) hc⟩, rfl⟩
    exact ⟨.unit ⟨i, InClu.of_th hx (by rw [thOf_name hn, hi]) hc⟩ ⟨b.fp, o'⟩, by simp [Event.mapE, ho']⟩

/-- **Cluster `c`'s execution**: `G` read on the initial values and the events acting for `c`. -/
noncomputable def clusterExec (hx : P.Executes runs G) (c : Clu) : Exec (ids Th Cta Clu L) {e // InClu G c e} :=
  pull G Subtype.val (InClu.pre hx)

/-- **Cluster `c`'s execution executes its runs**, read inside `G`. -/
theorem cluster (hx : P.Executes runs G) (c : Clu) :
    Embeds (clusterExec hx c) G Subtype.val ∧ (restrict P c).Executes (cluRuns P c runs) (clusterExec hx c) := by
  have hE : Embeds (clusterExec hx c) G Subtype.val := embeds_pull Subtype.val_injective (InClu.pre hx)
  obtain ⟨name, hinj, hcov, hn, hro, hcta, hclu, hsp, hhome, hans⟩ := id hx
  -- a name of a thread of `c`, or of an initial value, names the same event in `c`'s runs
  have hev : ∀ e, InClu G c e → (restrict P c).evAt (cluRuns P c runs) (name e) = P.evAt runs (name e) := fun e he => by
    have h := thOf_name hn e
    cases hm : name e with
    | init l => rfl
    | own t i k j => rw [hm] at h; simp [Prog.evAt, cluRuns, ownAt, he.th hx h]
    | unit t i u j => rw [hm] at h; simp [Prog.evAt, cluRuns, he.th hx h]
  refine ⟨hE, fun y => name y.1, fun a b h => Subtype.ext (hinj h), fun n hs => ?_, fun y => ?_, hro, hcta, hclu, hsp,
    hhome, hans⟩
  · cases n with
    | init l =>
      obtain ⟨e, he⟩ := hcov (.init l) hs
      have h' := hn e; rw [he] at h'
      cases hg : G.ev e <;> rw [hg] at h' <;> simp [Prog.evAt, Event.mapE] at h'
      exact ⟨⟨e, .inl ⟨_, _, hg⟩⟩, he⟩
    | own t i k j =>
      have ht : P.clu (P.cta t) = c := by by_contra hc; simp [Prog.evAt, cluRuns, hc, ownAt] at hs
      obtain ⟨e, he⟩ := hcov (.own t i k j) (by simpa [Prog.evAt, cluRuns, ht, ownAt] using hs)
      have h := thOf_name hn e; rw [he] at h
      exact ⟨⟨e, InClu.of_th hx h ht⟩, he⟩
    | unit t i u j =>
      have ht : P.clu (P.cta t) = c := by by_contra hc; simp [Prog.evAt, cluRuns, hc] at hs
      obtain ⟨e, he⟩ := hcov (.unit t i u j) (by simpa [Prog.evAt, cluRuns, ht] using hs)
      have h := thOf_name hn e; rw [he] at h
      exact ⟨⟨e, InClu.of_th hx h ht⟩, he⟩
  · rw [hev _ y.2, hn, hE.ev, Event.mapE_mapE]; rfl

theorem restrict_runs (hP : ShareNothing P) (hr : P.Runs runs) (c : Clu) : (restrict P c).Runs (cluRuns P c runs) := by
  have hm := (hP runs hr).2.2
  obtain ⟨hrun, hmet, hsch1, hsch2⟩ := hr
  refine ⟨fun t => ?_, fun t i k j l x ins h q o => ?_, fun t i j r h => hsch1 t i j r (ownAt_cluRuns h).2,
    fun t i c' ⟨r, j, h, ha⟩ => ?_⟩
  · by_cases ht : P.clu (P.cta t) = c <;> simp [cluRuns, restrict, ht, Run, hrun]
  · obtain ⟨ht, h⟩ := ownAt_cluRuns h
    rw [hmet t i k j l x ins h q o]
    refine ⟨fun ⟨t', i', k', j', y, h', hl⟩ => ?_, fun ⟨t', i', k', j', y, h', hl⟩ => ?_⟩
    · have ht' := (hm _ _ _ _ _ _ _ _ _ _ _ _ _ h' h).trans ht
      exact ⟨t', i', k', j', y, by simpa [ownAt, cluRuns, ht'] using h', by simpa [restrict, ht'] using hl⟩
    · obtain ⟨ht', h'⟩ := ownAt_cluRuns h'
      exact ⟨t', i', k', j', y, h', by simpa [restrict, ht'] using hl⟩
  · obtain ⟨-, h⟩ := ownAt_cluRuns h
    obtain ⟨h1, h2⟩ := hsch2 t i c' ⟨r, j, h, ha⟩
    exact ⟨fun t' i' ⟨r', j', h', ha'⟩ => h1 t' i' ⟨r', j', (ownAt_cluRuns h').2, ha'⟩, fun t' ht' => by
      simp [cluRuns, h2 t' ht']⟩

/-- A thread of no cluster's code has exited. -/
theorem exited_restrict {c : Clu} {t : Th} (ht : ¬P.clu (P.cta t) = c) (s : TState R) :
    Exited ((restrict P c).env t) s := by
  simp [Exited, restrict, ht]

theorem restrict_complete (hc : P.Complete runs) {c : Clu} (hn : ¬∃ t i, P.Cancels runs t i c) :
    (restrict P c).Complete (cluRuns P c runs) := fun t => by
  by_cases ht : P.clu (P.cta t) = c
  · obtain ⟨s, hs, h⟩ := hc t
    exact ⟨s, by simpa [restrict, cluRuns, ht] using hs, .inl (by simpa [restrict, ht] using h.resolve_right (ht ▸ hn))⟩
  · exact ⟨((restrict P c).env t).start, by simp [cluRuns, ht, Run], .inl (exited_restrict ht _)⟩

/-- A non-initial event is a thread's that ran: its cluster has a thread and was not cancelled. -/
theorem live (hx : P.Executes runs G) (hr : P.Runs runs) {e : E} (he : ¬G.IsInit e) :
    (∃ t, P.clu (P.cta t) = G.clu (G.originCta e)) ∧ ¬∃ t i, P.Cancels runs t i (G.clu (G.originCta e)) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -, hcta, hclu, -⟩ := hx
  obtain ⟨t, ht, hne⟩ : ∃ t, G.thOf e = some t ∧ runs t ≠ [] := by
    have h := hn e
    rw [thOf_name hn]
    cases hg : G.ev e with
    | init l v => exact absurd ⟨l, v, hg⟩ he
    | _ =>
      cases hm : name e with
      | init l => rw [hm, hg] at h; simp [Prog.evAt, Event.mapE] at h
      | own t i k j => refine ⟨t, rfl, fun h0 => ?_⟩; rw [hm] at h; simp [Prog.evAt, ownAt, h0] at h
      | unit t i u j => refine ⟨t, rfl, fun h0 => ?_⟩; rw [hm] at h; simp [Prog.evAt, h0] at h
  have hc : G.clu (G.originCta e) = P.clu (P.cta t) := by rw [originCta_of_thOf ht, hcta, hclu]
  refine ⟨⟨t, hc.symm⟩, fun ⟨t', i, h⟩ => hne ((hr.2.2.2 t' i _ h).2 t hc.symm)⟩

theorem cluster_admitted (hx : P.Executes runs G) (hs : Separated G fun _ => True) (h : G.Admitted) (c : Clu) :
    (clusterExec hx c).Admitted :=
  (cluster hx c).1.admitted (fun _ _ r hrf => ⟨⟨_, r.2.rf hs h.wf ⟨trivial, trivial⟩ hrf⟩, rfl⟩)
    InClu.po_succ h

/-- A thread event of `X` read in `X'`. -/
theorem Embeds.ev_own {F' : Type} {X' : Exec (ids Th Cta Clu L) F'} {f : F' → E} (hE : Embeds X' G f) {y : F'}
    {t : Th} {r : Th × Nat} {k : Nat} {x : Ev L} (h : G.ev (f y) = .own t r k x) : X'.ev y = .own t r k x := by
  rw [hE.ev] at h; cases h' : X'.ev y <;> rw [h'] at h <;> simp_all [Event.mapE]

/-- **What went wrong goes wrong in the cluster of an event it names.** -/
theorem wrong_restrict (hx : P.Executes runs G) (hs : Separated G fun _ => True) (h : G.Admitted) (hw : G.Wrong) :
    ∃ e, ¬G.IsInit e ∧ (clusterExec hx (G.clu (G.originCta e))).Wrong := by
  have hE := fun c => (cluster (c := c) hx).1
  have keep : ∀ e, InClu G (G.clu (G.originCta e)) e := fun e => .inr rfl
  rcases hw with ⟨l, a, b, hne, ha, hb, hia, hib, hla, hlb, hw, hsu, haw, hc1, hc2⟩ | ⟨i, hr, hi, hob, w, l, hrf, hlo⟩ |
    ⟨a, hmb, hph, hno⟩ | (⟨e, x, hx', hd⟩ | ⟨w, w', hco, hnx, hobj, hwo⟩ | ⟨e, l, hst, hl, hsp⟩) |
    ⟨i, w, hnc, hw, hiw, ho⟩ | ⟨i₁, w, l, rd, i₂, hi₁, hwo, hrf, hrd, hcta, hbb, t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂, he₁, han, he₂, hneq⟩
  · -- a race: the two accesses overlap, one writing
    have hb' := (keep a).sep hs trivial trivial hia (hw.imp (fun h => ⟨h, hb⟩) fun h => ⟨h, ha⟩) ⟨l, hla, hlb⟩
    refine ⟨a, hia, .inl ⟨l, ⟨a, keep a⟩, ⟨b, hb'⟩, fun h => hne (congrArg Subtype.val h), (hE _).IsMemOp _ |>.1 ha,
      (hE _).IsMemOp _ |>.1 hb, by rwa [← (hE _).IsInit], by rwa [← (hE _).IsInit], (hE _).In _ _ |>.1 hla,
      (hE _).In _ _ |>.1 hlb, hw.imp ((hE _).Writes _).1 ((hE _).Writes _).1, fun h => hsu (((hE _).SameUnit _ _).2 h),
      fun h => haw (((hE _).AtomicWith _ _).2 h), fun h => hc1 ((hE _).Cause InClu.po_succ h),
      fun h => hc2 ((hE _).Cause InClu.po_succ h)⟩⟩
  · -- a read of leftover contents: its source is kept
    have hw' := (keep i).rf hs h.wf ⟨trivial, trivial⟩ hrf
    exact ⟨i, hi, .inr (.inl ⟨⟨i, keep i⟩, ((hE _).Reads _).1 hr, by rwa [← (hE _).IsInit], by rwa [← (hE _).obj],
      ⟨w, hw'⟩, l, ((hE _).rf ..).2 hrf, by rwa [← (hE _).wv]⟩)⟩
  · -- an update outside its phase window
    have hia : ¬G.IsInit a := not_init_of_acc (by
      rcases hmb with ⟨_, _, hu⟩ | hu <;> simp only [Exec.upd?] at hu <;> split at hu <;> simp_all)
    refine ⟨a, hia, .inr (.inr (.inl ⟨⟨a, keep a⟩, ((hE _).mbUpdate _).1 hmb, by rwa [← (hE _).rv], ?_⟩))⟩
    rintro ⟨w, ⟨q, hq, h1, h2⟩, hsf, hiw, hph', hbb, hno'⟩
    refine hno ⟨w.1, ⟨⟨q.1, q.2.mapR Subtype.val⟩, by rw [(hE _).acc, Option.mem_def.1 hq]; rfl, by simpa using h1,
      by simpa using h2⟩, ((hE _).SameFp ..).2 hsf, by rwa [(hE _).IsInit], by
        have h2 := (hE (G.clu (G.originCta a))).rv ⟨a, keep a⟩; simp only at h2; rw [(hE _).rv, h2]; exact hph',
      (hE _).BaseOrBefore InClu.po_succ hbb, fun ⟨s, l, g, hrf, hwo, hsg, hga⟩ => hno' ?_⟩
    obtain ⟨hgw, haw, hgo⟩ := h.wf.co_wf _ _ hga
    have hs' := w.2.rf hs h.wf ⟨trivial, trivial⟩ hrf
    have hg' := (keep a).sep hs trivial trivial hia (.inl ⟨haw, .inr hgw⟩) hgo.symm
    exact ⟨⟨s, hs'⟩, l, ⟨g, hg'⟩, ((hE _).rf ..).2 hrf, ((hE _).WriteOnly _).1 hwo, ((hE _).co ..).2 hsg,
      ((hE _).co ..).2 hga⟩
  · -- an access outside its definition
    have hie := not_init_of_acc (G := G) (a := e) (by rw [Option.mem_def.1 hx']; rfl)
    have hx'' := Option.mem_def.1 hx'
    rw [show e = (⟨e, keep e⟩ : {e' // InClu G _ e'}).1 from rfl, (hE _).acc] at hx''
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx''
    exact ⟨e, hie, .inr (.inr (.inr (.inl (.inl ⟨⟨e, keep e⟩, y, hy, by simpa using hd⟩))))⟩
  · -- a store over an object's state
    obtain ⟨hww, hww', hwo'⟩ := h.wf.co_wf _ _ hco
    have hiw' : ¬G.IsInit w' := fun hi => by
      have hne : w ≠ w' := fun e => h.wf.co_irrefl w (e ▸ hco)
      obtain ⟨l, hl, -⟩ := id hwo'
      exact h.wf.co_irrefl w (h.wf.co_trans _ _ _ hco (h.wf.co_init _ _ hi hww' hww hwo'.symm hne.symm) ⟨l, hl, hl⟩)
    have hw' := (keep w').sep hs trivial trivial hiw' (.inl ⟨hww', .inr hww⟩) hwo'.symm
    exact ⟨w', hiw', .inr (.inr (.inr (.inl (.inr (.inl ⟨⟨w, hw'⟩, ⟨w', keep w'⟩, ((hE _).co ..).2 hco,
      fun x h1 h2 => hnx x.1 (((hE _).co ..).1 h1) (((hE _).co ..).1 h2), by rwa [← (hE _).wv],
      ((hE _).WriteOnly _).1 hwo⟩)))))⟩
  · -- a scoped access of a local byte
    have hie : ¬G.IsInit e := fun ⟨l', v, he⟩ => by simp [Exec.strong, Exec.scope?, Exec.acc?, he] at hst
    exact ⟨e, hie, .inr (.inr (.inr (.inl (.inr (.inr ⟨⟨e, keep e⟩, l, by rwa [← (hE _).strong],
      ((hE _).In ..).1 hl, by rwa [(hE _).space]⟩)))))⟩
  · -- `ld.global.nc` of written data
    obtain ⟨t, r, k, fp, v, hev⟩ := hnc
    have hrd : G.Reads i := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
    have hi' := (keep w).sep hs trivial trivial hiw (.inl ⟨hw, .inl hrd⟩) ho
    exact ⟨w, hiw, .inr (.inr (.inr (.inr (.inl ⟨⟨i, hi'⟩, ⟨w, keep w⟩, ((hE _).IsNc _).1 ⟨t, r, k, fp, v, hev⟩,
      ((hE _).Writes _).1 hw, by rwa [← (hE _).IsInit], ((hE _).Overlap ..).1 ho⟩))))⟩
  · -- a `try_cancel` issued after an observed failure
    obtain ⟨t, r, k, x, hrd'⟩ := hrd
    have hird : ¬G.IsInit rd := fun ⟨l', v, he⟩ => by rw [hrd'] at he; cases he
    have hw' := (keep rd).rf hs h.wf ⟨trivial, trivial⟩ hrf
    have hi₂ : InClu G (G.clu (G.originCta rd)) i₂ := by
      right; simp only [Exec.originCta, he₂, hrd']; rw [hcta]
    obtain ⟨i₁', hi₁', rfl⟩ := Option.map_eq_some_iff.1 (((hE (G.clu (G.originCta rd))).issueOf ⟨w, hw'⟩).symm.trans hi₁)
    refine ⟨rd, hird, .inr (.inr (.inr (.inr (.inr ⟨i₁', ⟨w, hw'⟩, l, ⟨rd, keep rd⟩, ⟨i₂, hi₂⟩, hi₁',
      ((hE _).WriteOnly _).1 hwo, ((hE _).rf ..).2 hrf, ((hE _).IsThread _).1 ⟨t, r, k, x, hrd'⟩,
      by rw [← (hE _).ctaOf, ← (hE _).ctaOf]; exact hcta, fun h => hbb ((hE _).BaseOrBefore InClu.po_succ h),
      t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂, (hE _).ev_own (y := i₁') he₁, by rw [(hE _).answer]; exact han,
      (hE _).ev_own (y := ⟨i₂, hi₂⟩) he₂, hneq⟩))))⟩


/-- A unit acts for its issue's thread. -/
theorem thOf_issue (hx : P.Executes runs G) {u i : E} (h : G.issueOf u = some i) : G.thOf u = G.thOf i := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  cases hu : G.ev u with
  | unit i' b =>
    simp only [Exec.issueOf, hu, Option.some.injEq] at h; subst h
    obtain ⟨t, n, k, j, r, b0, hne, -, -, hi, -⟩ := Prog.unit_name hn hu
    rw [thOf_name hn, thOf_name hn, hne, hi]
  | _ => simp [Exec.issueOf, hu] at h

/-- An initial value is the program's. -/
theorem init_val (hx : P.Executes runs G) {w : E} {l : L} {v : Val} (h : G.ev w = .init l v) : v = P.init l := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  have h' := hn w; rw [h] at h'
  cases hm : name w <;> rw [hm] at h' <;> simp [Prog.evAt, Event.mapE, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h'
  obtain ⟨rfl, rfl⟩ := h'; rfl

/-- With a thread, some cluster with a thread was not cancelled: a cancelling thread's own is not. -/
theorem exists_live (hr : P.Runs runs) (ht : Nonempty Th) :
    ∃ c, (∃ t, P.clu (P.cta t) = c) ∧ ¬∃ t i, P.Cancels runs t i c := by
  obtain ⟨t⟩ := ht
  by_cases h : ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t))
  · obtain ⟨t', i, r, j, hj, -⟩ := h
    refine ⟨_, ⟨t', rfl⟩, fun ⟨t'', i', h'⟩ => ?_⟩
    simp [ownAt, (hr.2.2.2 t'' i' _ h').2 t' rfl] at hj
  · exact ⟨_, ⟨t, rfl⟩, h⟩

/-- **A fault of a complete run is one of a cluster with a thread that no request cancelled**: an object held at the
end by an initial value, in any (there is one where an initial value is held). -/
theorem faulty_restrict (h0 : ∀ l, (P.init l).owed → Nonempty Th) (hx : P.Executes runs G) (hr : P.Runs runs)
    (hs : Separated G fun _ => True) (h : G.Admitted) (hf : G.Faulty) :
    ∃ c, (∃ t, P.clu (P.cta t) = c) ∧ (¬∃ t i, P.Cancels runs t i c) ∧ (clusterExec hx c).Faulty := by
  have hE := fun c => (cluster (c := c) hx).1
  rcases hf with hw | ⟨y, l, hrm, hil⟩ | ⟨w, hw, how, hlast⟩
  · obtain ⟨e, he, hw'⟩ := wrong_restrict hx hs h hw
    exact ⟨_, (live hx hr he).1, (live hx hr he).2, .inl hw'⟩
  · have hni : ¬G.IsInit y := hrm.elim (·.2.1) fun ⟨_, _, _, hu, _⟩ ⟨_, _, he⟩ => by simp [Exec.issueOf, he] at hu
    obtain ⟨hc, hn⟩ := live hx hr hni
    exact ⟨_, hc, hn, .inr (.inl ⟨⟨y, .inr rfl⟩, l, hrm.imp ((hE _).Remote ..).1 ((hE _).CancelIn ..).1,
      fun h' => hil ((hE _).InLifetime InClu.po_succ h')⟩)⟩
  · obtain ⟨c, hc, hn, hk⟩ : ∃ c, (∃ t, P.clu (P.cta t) = c) ∧ (¬∃ t i, P.Cancels runs t i c) ∧ InClu G c w := by
      by_cases hi : G.IsInit w
      · obtain ⟨l, v, hlv⟩ := hi
        have hv : G.wv w = P.init l := by rw [← init_val hx hlv]; simp [Exec.wv, hlv]
        obtain ⟨c, hc, hn⟩ := exists_live hr (h0 l (hv ▸ how)); exact ⟨c, hc, hn, .inl ⟨l, v, hlv⟩⟩
      · exact ⟨_, (live hx hr hi).1, (live hx hr hi).2, .inr rfl⟩
    exact ⟨c, hc, hn, .inr (.inr ⟨⟨w, hk⟩, ((hE _).Writes _).1 hw, by rwa [← (hE _).wv],
      fun w' h' => hlast w'.1 (((hE _).co ..).1 h')⟩)⟩

/-- **A thread stuck is stuck in its cluster.** -/
theorem undefined_restrict (hP : ShareNothing P) (hu : P.Undefined) :
    ∃ c, (∃ t, P.clu (P.cta t) = c) ∧ (restrict P c).Undefined := by
  obtain ⟨runs, hr, ⟨t, s, hrun, hex, hv⟩, E, G, hx, h⟩ := hu
  exact ⟨_, ⟨t, rfl⟩, _, restrict_runs hP hr _, ⟨t, s, by simpa [restrict, cluRuns] using hrun,
    by simpa [restrict] using hex, by simpa [restrict] using hv⟩, _, _, (cluster hx _).2,
    cluster_admitted hx ((hP runs hr).1 E G hx h) h _⟩

/-- **A stall is one of the cluster of a thread event it leaves undone**: the cluster's events done, read in the done
events' admitted execution, stall there; what enables a wait of the cluster, and the writes a wait reads, are its. -/
theorem hangs_restrict (hP : ShareNothing P) (hh : P.Hangs) :
    ∃ c, (∃ t, P.clu (P.cta t) = c) ∧ (restrict P c).Hangs := by
  obtain ⟨runs, hr, E, G, D, hx, hG, hend⟩ := hh
  obtain ⟨hinit, hen, hiss, hwait, ⟨e0, hth0, hd0⟩, H, hrt, hH, hcond⟩ := id hG
  have hs := (hP runs hr).2.1 E G D H hx hG hrt hH
  obtain ⟨hne, hnc⟩ := live hx hr (not_init_of_thread hth0)
  generalize hc0 : G.clu (G.originCta e0) = c at hne hnc
  have hE := (cluster hx c).1
  have hwt : ∀ b : {e // InClu G c e}, (clusterExec hx c).WaitsAt (fun y => D y.1) b ↔ G.WaitsAt D b.1 := fun b =>
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(hE.IsThread _).2 h1, h2, by rwa [hE.blocks], fun a ha => by
      obtain ⟨a, rfl⟩ := InClu.po_pred _ _ ha; exact h4 a ((hE.po ..).1 ha)⟩,
     fun ⟨h1, h2, h3, h4⟩ => ⟨(hE.IsThread _).1 h1, h2, by rwa [← hE.blocks], fun a ha => h4 _ ((hE.po ..).2 ha)⟩⟩
  let g : {y : {e // InClu G c e} // D y.1} → {e // D e} := fun y => ⟨y.1.1, y.2⟩
  have hpre : ∀ y, ∃ e, Event.mapE g e = H.ev (g y) := fun y => Event.pullback ((hrt.1 (g y)).trans (hE.ev y.1))
  have hEH : Embeds (pull H g hpre) H g :=
    embeds_pull (f := g) (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : {e // D e} => z.1) h))) hpre
  -- a done write overlapping a waiting memory operation of the cluster is the cluster's
  have hkeep : ∀ b : {e // InClu G c e}, G.WaitsAt D b.1 → G.IsMemOp b.1 → ∀ (w : {e // D e}) l, H.Writes w →
      H.In w l → G.In b.1 l → ∃ w', g w' = w := fun b hb hm w l h1 h2 h3 =>
    ⟨⟨⟨w.1, InClu.sep hs (.inr hb) (.inl w.2) (not_init_of_thread hb.1) (.inr ⟨(hrt.Writes w).1 h1, hm⟩)
      ⟨l, h3, (hrt.In w l).1 h2⟩ b.2⟩, w.2⟩, rfl⟩
  refine ⟨c, hne, cluRuns P c runs, restrict_runs hP hr c, _, clusterExec hx c, fun y => D y.1, (cluster hx c).2,
    ⟨fun e h => hinit _ ((hE.IsInit e).2 h), fun a e hd h => hen _ _ hd (hE.Enables InClu.po_succ h),
     fun u e hd h => hiss _ _ hd (by rw [hE.issueOf, h]; rfl), fun e ht hd => ?_,
     ⟨⟨e0, .inr hc0⟩, (hE.IsThread _).1 hth0, hd0⟩, pull H g hpre, ⟨fun x => ?_, hrt.2⟩, ?_, fun b hb => ?_⟩,
     fun t => ?_⟩
  · -- a thread event not done follows a wait of its thread
    obtain ⟨b, hb, hbe⟩ := hwait e.1 ((hE.IsThread _).2 ht) hd
    exact ⟨⟨b, hbe.elim (fun h => h ▸ e.2) fun hp => (InClu.po hp).2 e.2⟩, (hwt _).2 hb,
      hbe.imp (fun h => Subtype.ext h) (hE.po ..).1⟩
  · apply Event.mapE_injective (Subtype.val_injective (p := InClu G c))
    rw [← hE.ev x.1, Event.mapE_mapE]
    show Event.mapE (Subtype.val ∘ g) _ = _
    rw [← Event.mapE_mapE, ← hEH.ev, hrt.1]
  · refine hEH.admitted (fun w l r hrf => ?_) (fun a b hp => ⟨⟨⟨b.1, (InClu.po (hrt.po.1 hp)).1 a.1.2⟩, b.2⟩, rfl⟩) hH
    obtain ⟨hw, hrd, hl, hl'⟩ := hH.wf.rf_wf _ _ _ hrf
    have hrd' := (hrt.agree _).2.1.1 hrd
    exact ⟨⟨⟨w.1, InClu.sep hs (.inl r.2) (.inl w.2) (not_init_of_reads hrd') (.inr ⟨(hrt.Writes w).1 hw, .inl hrd'⟩)
      ⟨l, (hrt.In _ l).1 hl', (hrt.In w l).1 hl⟩ r.1.2⟩, w.2⟩, rfl⟩
  · have hb' := (hwt b).1 hb
    rcases hcond _ hb' with ⟨a, ha, hda⟩ | ⟨⟨w, l, h1, h2, h3⟩, v, hv, hans⟩
    · -- what enables a wait not done is a unit its thread issued, tracked by the wait
      left
      obtain ⟨t, r, k, x, hbx⟩ := hb'.1
      rcases ha with ⟨-, hp, -⟩ | ha | ⟨⟨hba, ⟨⟨u, -, hu⟩, -⟩ | htr⟩, hnrw⟩
      · exact absurd (hb'.2.2.2 a hp) hda
      · simp [Exec.issueOf, hbx] at ha
      · simp [Exec.issueOf, hbx] at hu
      obtain ⟨-, j, c', ⟨hj, -⟩, ht⟩ := id htr
      have hjb : G.po j b.1 := by
        unfold Exec.TrackedByArm at ht; rw [hbx] at ht
        rcases x with _ | _ | _ | _ | (_ | _ | _ | _) | _ | _ <;> simp only at ht <;> exact ht.1
      obtain ⟨t', _, _, _, _, _, _, hjx, -, -⟩ := id hjb
      have htj : G.thOf j = some t' := by simp [Exec.thOf, hjx]
      have hk := InClu.of_th hx ((thOf_issue hx hj).trans htj) (InClu.th hx ((InClu.po hjb).2 b.2) htj)
      exact ⟨⟨a, hk⟩, .inr (.inr ⟨⟨(hE.IsBodyAccess _).1 hba, .inr (hE.TrackedBy_back InClu.po_pred htr)⟩,
        by rwa [← hE.Reads, ← hE.Writes]⟩), hda⟩
    · -- the writes a waiting read returns from are the cluster's
      right
      obtain ⟨x, hx', -⟩ := Option.map_eq_some_iff.1 hans
      have hk := hkeep b hb' (isMemOp_of_acc hx')
      obtain ⟨w', rfl⟩ := hk w l h1 h2 h3
      refine ⟨⟨w', l, (hEH.Writes _).1 h1, (hEH.In ..).1 h2, (hE.In ..).1 h3⟩, v, ?_,
        by simpa [hE.acc, Option.map_map, Function.comp_def] using hans⟩
      rw [← hE.fp]
      refine hEH.returns (fun w l hw => hk w l hw.2.1 hw.2.2.1 hw.1) (fun w l => ?_) hv
      rw [← hE.In, ← hEH.Writes, ← hEH.In]
      refine and_congr_right fun hb3 => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h w' h1 h2 => ?_, fun h w' h1 h2 hc => h (g w') ((hEH.Writes _).2 h1) ((hEH.In ..).2 h2) ((hEH.co ..).1 hc)⟩
      obtain ⟨w', rfl⟩ := hk w' l h1 h2 hb3
      rw [← hEH.co]; exact h w' ((hEH.Writes _).1 h1) ((hEH.In ..).1 h2)
  · -- a thread of the cluster whose events are all done has exited: no request cancelled the cluster
    by_cases ht : P.clu (P.cta t) = c
    · obtain ⟨s, hrun, hfin⟩ := hend t
      refine ⟨s, by simpa [restrict, cluRuns, ht] using hrun, fun hall => .inl ?_⟩
      have := (hfin fun e he => ?_).resolve_right ?_
      · simpa [restrict, ht] using this
      · have hk := InClu.of_th hx he ht
        exact hall ⟨e, hk⟩ ((hE.thOf ⟨e, hk⟩).symm.trans he)
      · rintro ⟨e, t', q, r, -, he, hans⟩
        obtain ⟨name, -, -, hn, -⟩ := id hx
        obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn he
        exact hnc ⟨t', n, r, j, hj, ht ▸ hans⟩
    · exact ⟨((restrict P c).env t).start, by simp [cluRuns, ht, Run], fun _ => .inl (exited_restrict ht _)⟩

/-- **Outputs by clusters**: a property of a byte's last write (its footprint and value) where only cluster `c` writes
the byte, which every admitted execution of complete runs of `c` alone has, holds of the whole's when no request
cancelled `c`. -/
theorem final_of_cluster (hP : ShareNothing P) (c : Clu) (l : L) (Q : List L → Val → Prop)
    (hc : ∀ runs', (restrict P c).Complete runs' → (restrict P c).Runs runs' →
      ∀ (E' : Type) (G' : Exec (ids Th Cta Clu L) E'), (restrict P c).Executes runs' G' → G'.Admitted →
        ∀ w, G'.Writes w → G'.In w l → (∀ w', G'.Writes w' → G'.In w' l → ¬G'.co w w') → Q (G'.fp w) (G'.wv w))
    (hr : P.Runs runs) (hcmp : P.Complete runs) (hx : P.Executes runs G) (hadm : G.Admitted)
    (hown : ∀ w, G.Writes w → ¬G.IsInit w → G.In w l → G.clu (G.originCta w) = c)
    (hn : ¬∃ t i, P.Cancels runs t i c) :
    ∀ w, G.Writes w → G.In w l → (∀ w', G.Writes w' → G.In w' l → ¬G.co w w') → Q (G.fp w) (G.wv w) := by
  intro w hw hl hlast
  have hE := (cluster hx c).1
  have := hc _ (restrict_complete hcmp hn) (restrict_runs hP hr c) _ _ (cluster hx c).2
    (cluster_admitted hx ((hP runs hr).1 _ G hx hadm) hadm c)
    ⟨w, (em (G.IsInit w)).elim .inl fun hi => .inr (hown w hw hi hl)⟩ ((hE.Writes _).1 hw) ((hE.In ..).1 hl)
    fun w' h1 h2 h => hlast w'.1 ((hE.Writes _).2 h1) ((hE.In ..).2 h2) ((hE.co ..).1 h)
  rwa [← hE.fp, ← hE.wv] at this

end

/-- **Clusters sharing nothing written compose for `Prog.Safe`**: a program is safe when each cluster holding a thread
is, alone, and an object held at the start (`Val.owed`) has a thread to release it. -/
theorem safe_of_clusters [Finite Th] (P : Prog Th Cta Clu L R) (h0 : ∀ l, (P.init l).owed → Nonempty Th)
    (hP : ShareNothing P) (h : ∀ c, (∃ t, P.clu (P.cta t) = c) → (restrict P c).Safe) : P.Safe := by
  have hb := fun c (hc : ∃ t, P.clu (P.cta t) = c) => (h c hc).2.1
  choose n hn using fun t : Th => hb _ ⟨t, rfl⟩
  have := Fintype.ofFinite Th
  refine ⟨fun hu => ?_, ⟨Finset.univ.sup n, fun runs hr E G hx hG => ?_⟩, fun hh => ?_⟩
  · obtain ⟨c, hc, hu'⟩ := undefined_restrict hP hu; exact (h c hc).1 hu'
  · have hs := (hP runs hr).1 E G hx hG
    have hcl := fun c (hc : ∃ t, P.clu (P.cta t) = c) => (hb c hc).choose_spec _ (restrict_runs hP hr c) _ _
      (cluster hx c).2 (cluster_admitted hx hs hG c)
    refine ⟨fun t => ?_, fun hw => ?_, fun hcomp hf => ?_⟩
    · have := (hn t _ (restrict_runs hP hr _) _ _ (cluster hx _).2 (cluster_admitted hx hs hG _)).1 t
      simp [cluRuns] at this
      exact this.trans (Finset.le_sup (Finset.mem_univ t))
    · obtain ⟨e, he, hw'⟩ := wrong_restrict hx hs hG hw
      exact (hcl _ (live hx hr he).1).2.1 hw'
    · obtain ⟨c, hc, hnc, hf'⟩ := faulty_restrict h0 hx hr hs hG hf
      exact (hcl c hc).2.2 (restrict_complete hcomp hnc) hf'
  · obtain ⟨c, hc, hh'⟩ := hangs_restrict hP hh; exact (h c hc).2.2 hh'

/-- **A launch's claim is its clusters'** (`KLaunch.prog`; with one CTA a cluster, its CTAs'): no initial value of a
launch is held. -/
theorem KLaunch.safe_of_ctas {ℓ : KLaunch} {d : KDecoded} (hP : ShareNothing (ℓ.prog d))
    (h : ∀ c : Nat, c < ℓ.nctas → (restrict (ℓ.prog d) c).Safe) : (ℓ.prog d).Safe := by
  refine safe_of_clusters (ℓ.prog d) (fun l hl => absurd hl ?_) hP fun c ⟨t, ht⟩ =>
    h c (by rw [← ht]; exact Nat.lt_of_le_of_lt ((ℓ.clusters d).clu_le _) t.1.isLt)
  cases l with
  | byte v p b => cases p <;> simp only [KLaunch.prog, KLaunch.init, Loc.init] <;> (repeat' split) <;> simp [Val.owed]
  | heap k b => simp only [KLaunch.prog, KLaunch.init, Loc.init]; split <;> simp [Val.owed]
  | alloc => simp only [KLaunch.prog, KLaunch.init, Loc.init]; decide
  | _ => simp [KLaunch.prog, KLaunch.init, Loc.init, Val.owed]

end Lachesis.KernelProof
