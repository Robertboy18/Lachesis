import Proofs.Kit.Barriers.Phase.Startup
import Proofs.Kit.Barriers.Trace.Last
import Proofs.Kit.Barriers.Trace.Paths

/-!
# The round of a CTA entry meeting

If a lane begins with consecutive synchronizations, the n-th return
receives every other lane's n-th arrival. The schedule need not list
different roles' arrivals or acquires in the same order. Each earlier
phase needs its own preceding wait. Each later post is after the prior
return and so cannot contribute to that return.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {Q : Type} {c : Crew Q} {mode : LocalWord → Mode}
  {code : EventList} {win : Nat → Nat} {T : List (Stamp LocalWord Nat)}
  {a i n : Nat} {w : LocalWord}

def Meets (ps : List Pulse) (w : LocalWord) (n : Nat) :=
  ∀ m, m < n → (∃ u, ps[2*m]? = some (.post w u)) ∧ ps[2*m+1]? = some (.wait w none)

namespace Crew.Indexed

variable (D : c.Indexed win code mode T)
  (front : (T.map Stamp.toPacket).Pairwise fun x y => x.role = y.role → y.word = w → x.word = w)
  (ha : a < c.roles) (hi : i < c.size a)
  (start : Meets (code.flatMap (c.portion win a i)) w n)

include D front ha hi start in
theorem meeting (m : Nat) (hm : m < n) :
    ∃ q ∈ T, q.role = a ∧ q.word = w ∧ q.action = .wait none ∧
      c.pos win code q i 0 = 2*m+1 ∧ q.phase = m+1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨q,hq,role,word,test,whereAt⟩ := D.from_wait ha hi (start m hm).2
    refine ⟨q,hq,role,word,test,whereAt.symm,?_⟩
    obtain ⟨x,prev,phase⟩ := D.cert.named hq test
    have hx := prev.member
    have xr := prev.role.trans role
    have xw := prev.word.trans word
    obtain ⟨j,hj,atPost⟩ := D.named hq (role.symm ▸ hi) test prev
    have xp : c.pos win code x i j = 2*m := by omega
    have low : m ≤ x.phase := by
      by_cases zero : m = 0
      · omega
      obtain ⟨y,hy,yr,yw,yt,yp,yh⟩ := ih (m-1) (by omega) (by omega)
      have hlt : y.rank < x.rank := by
        rcases lt_trichotomy y.rank x.rank with le|eq|lt
        · exact le
        · obtain rfl := D.same hy hx eq
          have := prev.nonempty
          simp [Stamp.width,yt] at this
        have := D.earlier (k := 0) hx hj (xr.trans yr.symm) lt
        omega
      exact (show m = y.phase by omega).trans_le (le_of_not_gt fun lt =>
        (not_lt_of_ge hlt.le) (D.cert.earlier hx prev.nonempty hy ⟨none,yt⟩ (xw.trans yw.symm) lt))
    suffices x.phase ≤ m by omega
    by_cases zero : x.phase = 0
    · omega
    obtain ⟨y,hy,yw,yh,prior⟩ := D.cert.again front x hx xw prev.nonempty (by omega)
    obtain ⟨t,yt⟩ := prior.waits
    have yr := prior.role.trans xr
    obtain ⟨ey,pos⟩ := D.waiting hy (yr.symm ▸ hi) yt
    have earlier := D.earlier (k := j) hy pos prior.role prior.before
    let k := c.pos win code y i 0 / 2
    have lt : k < m := by unfold k; omega
    rw [yr] at ey
    by_cases even : c.pos win code y i 0 = 2*k
    · obtain ⟨u,hu⟩ := (start k (by omega)).1
      rw [even,hu] at ey
      cases ey
    obtain ⟨z,hz,zr,_,zt,zp,zh⟩ := ih k lt (by omega)
    have pos' := (D.waiting hz (zr.symm ▸ hi) zt).2
    have eq : c.pos win code y i 0 = c.pos win code z i 0 := by unfold k at *; omega
    obtain ⟨rfl,_⟩ := D.unique hy hz pos pos' (yr.trans zr.symm) eq
    omega

end Crew.Indexed

end Lachesis.Flow.Barriers

/-!
## Recover the particular arrival of any lane

The role's schedule position gives an occurrence in one tape. From an
acquire that really occurred, use the derived phase to obtain that
arrival in the admitted execution, including on a restriction.
-/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol

variable {Q Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E} {c : Crew Q}
  {mode : LocalWord → Mode} {code : EventList} {T : List (Stamp LocalWord Nat)}
  {f : Chart Th L E} {a i h j n m v : Nat} {w : LocalWord} {b : E} {p : Pulse}

theorem receives (H : f.Reads c code runs G) (D : c.Indexed f.winner code mode T)
    (front : (T.map Stamp.toPacket).Pairwise fun x y => x.role = y.role → y.word = w → x.word = w)
    (publish : let plan := (f.layout c code G).plan mode T
               ∀ {k e}, plan.wait w k e → plan.Reached G w k e)
    (ha : a < c.roles) (hi : i < c.size a) (hh : h < c.roles) (hj : j < c.size h)
    (first : Meets (code.flatMap (c.portion f.winner a i)) w n)
    (other : Meets (code.flatMap (c.portion f.winner h j)) w n)
    (lt : m < n)
    (mark : (f.marks a i)[2*m+1]? = some (v,p)) (hb : f.present G (f.thread a i) v b) :
    ∃ z u r, (f.marks h j)[2*m]? = some (r,.post w u) ∧
      ((f.layout c code G).plan mode T).Arr w z ∧ Source G (f.thread h j) r z ∧ G.Sync z b := by
  obtain ⟨q,hq,rfl,qw,qt,qp,qh⟩ := D.meeting front ha hi first m lt
  have done := publish (k := m+1) (e := b)
    ⟨q,hq,qw,qh,⟨none,qt⟩,i,v,p,hi,by rw [qp]; exact mark,hb⟩
  obtain ⟨y,hy,rfl,yw,yt,yp,yh⟩ := D.meeting front hh hj other m lt
  obtain ⟨x,prev,hx⟩ := D.cert.named hy yt
  obtain ⟨l,hl,eq⟩ := D.named hy hj yt prev
  have fits := D.fits x prev.member
  have pos := prev.nonempty
  obtain ⟨k,⟨hk,lookup⟩,_⟩ := c.locate _ fits (H.winner _ (Crew.fits.role_lt _ _ fits))
    pos (prev.role.symm ▸ hj) hl
  have xw := prev.word.trans yw
  have bound := D.cert.bounds prev.member hk
  rw [xw] at bound
  obtain ⟨z,hz,_,_,sync⟩ := done m (Nat.lt_succ_self _) k bound
  obtain ⟨x',hx',h1,h2,hk',present⟩ := hz
  have same := D.cert.owner hx' prev.member hk' hk (h1.trans xw.symm) (by omega)
  subst x'
  obtain ⟨j',l',r,found,put,_,src⟩ := sent H D prev.member (D.cert.update prev.member hk) present
  rw [lookup] at found
  cases found
  rw [show c.pos f.winner code x j l = 2*m from by omega,prev.role,xw] at put
  rw [prev.role] at src
  exact ⟨z,_,r,put,⟨m,k,x,prev.member,h1,h2,hk,present⟩,src,sync⟩

end Lachesis.Flow.Barriers.Chart

/-!
## Who initializes a shared counter

Check the layout of the opening edge. For each role, enumerate the
winner of that role alone. The collected list of words must be the
same. Concatenating those per-role lists must give each offset once.
Thus the choice of one initializing thread is made by the execution
and need not be supplied in a proof.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

def seeds (ps : List Pulse) : List (Nat × Nat) :=
  ps.filterMap fun
  | .init b n => some (b,n)
  | _ => none

theorem mem_seeds {xs : List Pulse} {b n} : (b,n) ∈ seeds xs ↔ .init b n ∈ xs := by
  rw [seeds,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,eq⟩
    cases x <;> cases eq
    exact hx
  exact fun h => ⟨_,h,rfl⟩

variable {Q R : Type} (c : Crew Q) (q : Q) (l : Lane Q) (a : Schedule R LocalWord Nat)

/-- The last opening round, starting at zero. The kernel can choose
any common number of entry meetings. Initialization may occur before
any of them, including between consecutive meetings. -/
def Lane.opened (code : EventList) (w : LocalWord) (m : Nat) : Bool :=
  let z := project code l.role l.seats
  let ps := l.insertInits q z
  (List.range (m+1)).all (fun j =>
    (z[2*j]?.any fun p => match p with | .post v _ => w == v | _ => false) &&
      z[2*j+1]? == some (.wait w none)) &&
    (List.range ps.length).all fun i =>
      match ps[i]? with
      | some (.init ..) => (signals (ps.take i)).length ≤ 2*m
      | _ => true

def Crew.inits (code : EventList) (r k : Nat) :=
  (c.members r).flatMap fun i =>
    let u := c.lane r i (i == k)
    seeds (u.insertInits q (project code u.role u.seats))

def Crew.roots (code : EventList) :=
  (List.range c.roles).flatMap fun r => c.inits q code r 0

def Crew.starts (w : LocalWord) (m : Nat) : Bool :=
  let first := (opening a).1
  let roots := c.roots q first
  (List.range c.roles).all (fun r => (c.members r).all fun k =>
    c.inits q first r k == c.inits q first r 0) &&
  decide (roots.map Prod.fst).Nodup && roots.all (fun (b,n) =>
    (b % 8 == 0) && decide ((a.mode (.mb b)).state 0 ∅ = .mbar (.fresh n))) &&
  c.lanes.all (fun l => l.opened q first w m)

variable {c q l a} {m : Nat} {w : LocalWord} {code : EventList}

structure Prepared (c : Crew Q) (q : Q) (a : Schedule R LocalWord Nat)
    (w : LocalWord) (m : Nat) : Prop where
  meets : ∀ l ∈ c.lanes, Meets (project (opening a).1 l.role l.seats) w (m+1)
  before : ∀ l ∈ c.lanes, ∀ b n, .init b n ∈ (l.first a q).2.2 →
    ∃ xs ys, (l.first a q).2.2 = xs ++ .init b n :: ys ∧ (signals xs).length ≤ 2*m
  same : ∀ r, r < c.roles → ∀ k, k < c.size r →
    c.inits q (opening a).1 r k = c.inits q (opening a).1 r 0
  unique : ((c.roots q (opening a).1).map Prod.fst).Nodup
  mode : ∀ b n, (b,n) ∈ c.roots q (opening a).1 →
    b % 8 = 0 ∧ (a.mode (.mb b)).state 0 ∅ = .mbar (.fresh n)

theorem Crew.prepare (ok : c.starts q a w m) : Prepared c q a w m := by
  simp only [starts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    members,List.mem_range,Lane.opened] at ok
  obtain ⟨⟨⟨same,unique⟩,init⟩,lanes⟩ := ok
  refine ⟨?_,?_,same,unique,fun b n h => init (b,n) h⟩
  · intro l member j hj
    obtain ⟨hp,hw⟩ := (lanes l member).1 j hj
    refine ⟨?_,hw⟩
    cases he : (project (opening a).1 l.role l.seats)[2*j]? with
    | none => rw [he] at hp; contradiction
    | some p =>
      rw [he] at hp
      cases p <;> try contradiction
      exact ⟨_,by rw [beq_iff_eq.mp hp]⟩
  intro l member b n hi
  obtain ⟨i,he⟩ := List.mem_iff_getElem?.mp hi
  have h := (lanes l member).2 i (List.getElem?_eq_some_iff.mp he).1
  let ps := (l.first a q).2.2
  have hit : ps[i]? = some (.init b n) := he
  change ∃ xs ys, ps = xs ++ _ :: ys ∧ _
  refine ⟨ps.take i,ps.drop (i+1),?_,?_⟩
  · obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  change (match ps[i]? with
      | some (.init ..) => decide ((signals (ps.take i)).length ≤ 2*m)
      | _ => true) = true at h
  simpa [hit] using h

/-- The entry plan is established before any mbarrier lifetime is
known. The covered offsets may include inactive ones. -/
structure Startup [DecidableEq R] (c : Crew Q) (q : Q) (a : Schedule R LocalWord Nat) (b : BarId)
    (m : Nat) (offsets : List Nat) : Prop extends Prepared c q a (.bar b.val) m where
  named : (a.mode (.bar b.val)).named
  listed : ∀ xs, a.Path a.start xs → ∀ p ∈ xs, p.word.listed a.mode offsets
  first : ∃ qs, a.starts qs (.bar b.val)
  covers : ∀ o ∈ offsets, o ∈ (c.roots q (opening a).1).map Prod.fst

variable [DecidableEq R]

def Crew.startup (c : Crew Q) (q : Q) (b : BarId) (m : Nat) (offsets : List Nat)
    (a : Schedule R LocalWord Nat) (states : List R) : Bool :=
  (a.mode (.bar b.val)).named && a.starts states (.bar b.val) && a.addresses states offsets &&
    c.starts q a (.bar b.val) m &&
    offsets.all fun o => o ∈ (c.roots q (opening a).1).map Prod.fst

theorem Crew.startup_ok {b : BarId} {offsets states} (ok : c.startup q b m offsets a states) :
    Startup c q a b m offsets := by
  simp only [startup,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨named,early⟩,keys⟩,entry⟩,cover⟩ := ok
  exact ⟨prepare entry,named,fun _ => Schedule.addresses_ok early keys,⟨_,early⟩,cover⟩

end Lachesis.Flow.Barriers
