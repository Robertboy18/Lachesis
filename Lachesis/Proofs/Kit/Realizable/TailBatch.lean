import Proofs.Kit.Realizable.TailTimeline

/-!
# Completing a warp after synchronization

Once the allocator permits a grant, choose its base, read the cells and
store the address. All three footprints miss the warp's meeting word.
The extra arrival therefore releases every lane's final wait.
-/

namespace Lachesis.Realizable.Lane

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d} {t : Th ℓ} {M : Mem}

theorem grant_scan (geo : Layout.Facts ℓ d) (hm : M.Ok)
    (lead : Th ℓ) {n k : Nat} {ld : List Loc} {v : Val}
    (arr : (M (a.slot t)).2 = .arrived n) (size : k ≤ 16)
    (dest : ∀ l ∈ ld, Byte l)
    (read : Mem.Read d M [.alloc t.1] v) (room : (Cond.room k).eval v = some true) :
    ∃ b cs u, Val.fits v b k ∧ ((ℓ.prog d).env lead).span (32 * b) 128 (32 * k) = some cs ∧
      let ys := [[Ev.acc ⟨[.alloc t.1], .rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩],
        [.acc ⟨cs, .rmw .weak (.alloc b k) none u⟩], [.acc ⟨ld, .write .weak (32 * b)⟩],
        [.acc ⟨[a.slot t], .rmw .weak .rendezvousArrive none (.arrived n)⟩]]
      let N := (rows ys).flatten.foldl Effect.advance M
      Scan d M (rows ys).flatten ∧ (N (a.slot t)).2 = .arrived (n+1) ∧
        ∀ c j, N (.bar c j) = M (.bar c j) := by
  obtain ⟨b,fits,span⟩ := grant (ℓ := ℓ) (d := d) lead.1 lead.2 room
  obtain ⟨cs,hcs⟩ := Option.isSome_iff_exists.mp span
  have cells := (geo.span hcs le_rfl (by omega)).2.2
  let op := Upd.alloc b k
  let A := M.put [.alloc t.1] ((op.eval v).getD v)
  have ok : A.Ok := hm.put (fp := [.alloc t.1]) (by simp) _
  obtain ⟨u,hu⟩ := Single.read (d := d) ok cells
  let B := A.put cs ((op.eval u).getD u)
  let D := B.put ld (.num (32*b))
  have keep (l : Loc) (ha : l ≠ .alloc t.1) (hb : ¬Byte l) (hc : ¬Cell l) :
      D l = M l := by
    have ncs : l ∉ cs := fun h => hc (cells _ h)
    have nld : l ∉ ld := fun h => hb (dest _ h)
    simp [D,B,A,Mem.put,ncs,nld,ha]
  have he : (D (a.slot t)).2 = .arrived n := by
    rw [keep _ (by intro h; cases h) (by rintro ⟨_,⟨⟩⟩) (by rintro ⟨_,_,_,e⟩; cases e)]
    exact arr
  refine ⟨b,cs,u,fits,hcs,?_,?_,?_⟩
  · refine ⟨⟨?_,fun _ => beq_iff_eq.mpr room⟩,Single.okRead hu rfl rfl,Single.okWrite rfl rfl,
      Single.okRead (arrived he) rfl rfl,trivial⟩
    intro w hw
    obtain rfl : v = w := Option.some.inj hw
    exact read
  · change (D.put [a.slot t] (.arrived (n+1)) (a.slot t)).2 = _
    simp [Mem.put]
  · intro c j
    change D.put [a.slot t] (.arrived (n+1)) (.bar c j) = _
    rw [Mem.put,ite_eq_right (show Loc.bar c j ∉ [a.slot t] from by
      intro h
      cases List.mem_singleton.mp h)]
    exact keep _ (by simp) (by simp [Byte]) (by simp [Cell])


/-- Schedule the lead lane's grant first and then all waits, including
that lane's own wait. -/
theorem signal {us : List (Th ℓ)} {lead : Th ℓ} {l : Loc}
    (nd : us.Nodup) (hl : lead ∈ us) {first : List (List (Ev Loc))}
    (scan : Scan d M (rows first).flatten)
    (arr : ((rows first).flatten.foldl Effect.advance M l).2 = .arrived (us.length + 1))
    (keep : ∀ c j, (rows first).flatten.foldl Effect.advance M (.bar c j) = M (.bar c j))
    {P : Th ℓ → List (List (Ev Loc)) → Prop}
    (post : P lead (first ++ [[.acc ⟨[l], .read .weak (.wait (.reached (us.length + 1)))
      (.arrived (us.length + 1))⟩]]))
    (other : ∀ u ∈ us, u ≠ lead → P u [[.acc ⟨[l], .read .weak (.wait (.reached (us.length + 1)))
      (.arrived (us.length + 1))⟩]]) :
    ∃ xs : Timeline (Th ℓ), Scan d M (Timeline.events xs) ∧
      (∀ c b, (Timeline.events xs).foldl Effect.advance M (.bar c b) = M (.bar c b)) ∧
      (∀ u ∈ us, ∃ ys, P u ys ∧ Timeline.column xs u = rows ys) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  obtain ⟨xs,hs,eq,col⟩ := shared_wait (d := d) (e := .reached (us.length + 1)) nd (fun _ => .weak)
    (arrived arr) (by simp [Cond.eval])
  refine ⟨Timeline.atThread lead (rows first) ++ xs,?_,?_,?_,?_⟩
  · rw [Timeline.events_append,Timeline.events_at]
    exact scan.append hs
  · rw [Timeline.events_append,Timeline.events_at,List.foldl_append,eq]
    exact keep
  · intro u hu
    rw [Timeline.column_append,Timeline.column_at,col,ite_eq_left hu]
    by_cases e : u = lead
    · subst u
      exact ⟨_,post,by simp [rows]⟩
    · exact ⟨_,other _ hu e,by simp [Ne.symm e]⟩
  · intro u hu
    have ne : lead ≠ u := by rintro rfl; exact hu hl
    rw [Timeline.column_append,Timeline.column_at,col,ite_eq_right ne,ite_eq_right hu]
    rfl

/-! ## Tail decision for a whole warp

The common waits are behind the warp. CTA barriers are batched across
warps elsewhere. Of the remaining instructions only cluster waits and
allocation can block. Their failed reads persist in any final memory
agreeing on the corresponding words. -/

variable {j : Duty}

def Ready (a : Cut ℓ d) (t : Th ℓ) (M : Mem) : Duty → Prop
  | .immediate => True
  | .cluster => ∃ v, Mem.Read d M [((ℓ.prog d).env t).round ((a.s t).clu / 2)] v ∧
      (Cond.reached ((ℓ.prog d).env t).cluSize).eval v = some true
  | .grant k => ∃ v, Mem.Read d M [.alloc t.1] v ∧ (Cond.room k).eval v = some true
  | .cta .. => False

theorem tails (geo : Layout.Facts ℓ d) {M : Mem} (hM : M.Ok)
    (us : List (Th ℓ)) (nd : us.Nodup)
    (slot : ∀ u ∈ us, a.slot u = a.slot t)
    (peers : ∀ u ∈ us, ((ℓ.prog d).env u).peers = us.length)
    (leader : ∃ v ∈ us, ∀ u ∈ us, ((ℓ.prog d).env u).leads = true ↔ u = v)
    (arr : (M (a.slot t)).2 = .arrived us.length)
    (noncta : ∀ b k wait, j ≠ .cta b k wait) (size : ∀ k, j = .grant k → k ≤ 16)
    (P : Th ℓ → List (List (Ev Loc)) → Prop)
    (tail : ∀ u ∈ us, Tail d ((ℓ.prog d).env u) (a.s u) (P u) j) :
    (Ready a t M j → ∃ xs : Timeline (Th ℓ), Scan d M (Timeline.events xs) ∧
      (∀ c b, (Timeline.events xs).foldl Effect.advance M (.bar c b) = M (.bar c b)) ∧
      (∀ u ∈ us, ∃ ys, P u ys ∧ Timeline.column xs u = rows ys) ∧
      (∀ u ∉ us, Timeline.column xs u = [])) ∧
    (¬Ready a t M j → ∀ u ∈ us, ∃ ys, P u ys ∧
      ∀ N : Mem, N.Ok → N (a.slot t) = M (a.slot t) →
      N (.alloc t.1) = M (.alloc t.1) →
      N (((ℓ.prog d).env t).round ((a.s t).clu / 2)) = M (((ℓ.prog d).env t).round ((a.s t).clu / 2)) →
      Stalled d N ⟨ys,[]⟩ 0) := by
  cases j with
  | cta b k wait => exact (noncta b k wait rfl).elim
  | immediate =>
    refine ⟨fun _ => ?_,fun h => (h trivial).elim⟩
    let Q := fun (_ : Nat) (N : Mem) => N.Ok ∧ ∀ c b, N (.bar c b) = M (.bar c b)
    let R := fun u zs => ∃ ys, P u ys ∧ zs = rows ys
    have step (u) (hu : u ∈ us) (i : Nat) (N : Mem) (hn : Q i N) :
        ∃ zs, R u zs ∧ Scan d N zs.flatten ∧ Q (i+1) (zs.flatten.foldl Effect.advance N) := by
      obtain ⟨ys,hp,scan,ok,keep⟩ := tail _ hu N hn.1
      exact ⟨rows ys,⟨ys,hp,rfl⟩,scan,ok,fun c b => (keep c b).trans (hn.2 c b)⟩
    obtain ⟨xs,scan,final,cols⟩ := visit nd (Q := Q) ⟨hM,fun _ _ => rfl⟩ step
    exact ⟨xs,scan,final.2,cols⟩
  | cluster =>
    let env := (ℓ.prog d).env t
    let l := env.round ((a.s t).clu / 2)
    have use (u) (hu : u ∈ us) (v : Val) :
        P u [[.acc ⟨[l],.read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) v⟩]] := by
      have h := tail _ hu v
      have hr : ((ℓ.prog d).env u).round = env.round := by
        simp only [env,KLaunch.prog,KLaunch.env,Front.threadEnv,(a.slot_iff.mp (slot u hu)).1]
      rw [hr,(a.sync (slot u hu)).2] at h
      exact h
    constructor
    · rintro ⟨v,hv,yes⟩
      obtain ⟨xs,hs,eq,col⟩ := shared_wait nd (fun _ => .strong .acquire .cluster) hv yes
      exact ⟨xs,hs,fun _ _ => by rw [eq],fun u hu => ⟨_,use _ hu v,(col u).trans (ite_eq_left hu)⟩,
        fun u hu => (col u).trans (ite_eq_right hu)⟩
    · intro no u hu
      obtain ⟨v,hv,fail⟩ := denied (d := d) (l := l) (e := .reached env.cluSize) hM no
      refine ⟨_,use _ hu v,?_⟩
      intro N _ _ _ he
      refine ⟨⟨[l],.read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) v⟩,
        v,rfl,rfl,by simp,?_,fail⟩
      exact Mem.Read.congr hv (fun _ h => (List.mem_singleton.mp h).symm ▸ he.symm)
  | grant k =>
    obtain ⟨lead,hl,unique⟩ := leader
    have use := tail _ hl
    simp only [Tail,(unique _ hl).mpr rfl,ite_true] at use
    obtain ⟨la,ld,ha,hbyte,⟨b,cs,hcs⟩,post⟩ := use
    have hal : la = .alloc t.1 := by
      change some (Loc.alloc lead.1) = some la at ha
      rw [← Option.some.inj ha,(a.slot_iff.mp (slot _ hl)).1]
    have eq : ((ℓ.prog d).env lead).meet (a.s lead).meets = a.slot t := slot _ hl
    rw [eq,peers _ hl,hal] at post
    have follower (u) (hu : u ∈ us) (ne : u ≠ lead) (v : Val) :
        P u [[.acc ⟨[a.slot t], .read .weak (.wait (.reached (us.length + 1))) v⟩]] := by
      have h := tail _ hu
      simp only [Tail] at h
      have he : ((ℓ.prog d).env u).meet (a.s u).meets = a.slot t := slot _ hu
      rw [ite_eq_right ((unique _ hu).not.mpr ne),he,peers _ hu] at h
      exact h v
    constructor
    · rintro ⟨v,hv,yes⟩
      obtain ⟨b,cs,u,fits,span,scan,count,keep⟩ :=
        grant_scan geo hM lead arr (size _ rfl) hbyte hv yes
      exact signal nd hl scan count keep
        (post v b cs u (.arrived us.length) (.arrived (us.length+1)) fits span)
        (fun u hu ne => follower u hu ne _)
    · intro no u hu
      by_cases e : u = lead
      · subst u
        obtain ⟨v,hv,fail⟩ := denied (d := d) (l := .alloc t.1) (e := .room k) hM no
        refine ⟨_,post .leftover b cs .leftover .leftover .leftover rfl hcs,?_⟩
        intro N _ _ he _
        refine ⟨⟨[.alloc t.1],.rmw .weak (.alloc b k) (some (.wait (.room k))) .leftover⟩,
          v,rfl,rfl,by simp,?_,fail⟩
        exact Mem.Read.congr hv (fun _ h => (List.mem_singleton.mp h).symm ▸ he.symm)
      · refine ⟨_,follower _ hu e (.arrived us.length),?_⟩
        intro N _ he _ _
        refine ⟨⟨[a.slot t],.read .weak (.wait (.reached (us.length+1))) (.arrived us.length)⟩,
          .arrived us.length,rfl,rfl,by simp,arrived ((congrArg Prod.snd he).trans arr),?_⟩
        simp [Op.withVal,Op.answers,Cond.eval]

end Lachesis.Realizable.Lane
