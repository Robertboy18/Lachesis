import Proofs.Kit.Barriers.Phase.Counts
import Proofs.Kit.Barriers.Trace.Project

/-! # Check a return by every consumer and preceding waits at the producer -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {R : Type} (a : Schedule R LocalWord Nat) (w v : LocalWord) (r n : Nat)

structure Recycle : Prop where
  sender : ∀ q, sendsFrom a w r q
  reuse : ∀ q, Turn.before a w w r 0 q
  receive : ∀ q, Turn.before a w v r 1 q
  giveBack : ∀ i, i < n → ∀ q, Turn.check a w v i q

def recycle (q : R) :=
  sendsFrom a w r q && Turn.before a w w r 0 q && Turn.before a w v r 1 q &&
    (List.range n).all (fun i => Turn.check a w v i q)

theorem Recycle.accept (h : ∀ q, recycle a w v r n q) : Recycle a w v r n := by
  simp only [recycle,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact ⟨fun q => (h q).1.1.1,fun q => (h q).1.1.2,fun q => (h q).1.2,fun i hi q => (h q).2 i hi⟩

variable {a w v r n}

theorem Recycle.origin (h : Recycle a w v r n) {s : Script a} {x : Stamp LocalWord Nat}
    (mem : x ∈ s.trace) (word : x.word = w) (pos : 0 < x.width) : x.role = r := by
  have act := s.checked.update mem (Stamp.covers.left pos)
  have recursor {q xs} (path : a.Path q xs) (atX : x.toPacket ∈ xs) : x.role = r := by
    induction path with
    | stop => contradiction
    | @more q l _ _ next _ ih =>
      rcases List.mem_append.mp atX with here | later
      · have ok := h.sender q
        simp only [sendsFrom,List.all_eq_true] at ok
        simpa [word,act] using ok _ next _ here
      exact ih later
  exact recursor s.path (List.mem_map_of_mem mem)

end Lachesis.Flow.Barriers

/-! ## A returned acquire has a particular release seat belonging to the same lane -/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol Prog

variable {Q R Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {c : Crew Q} {a : Schedule R LocalWord Nat} {s : Script a} {code : EventList}
  {w v : LocalWord} {r : Nat} {f : Chart Th L E}
  {t : Th} {x : Stamp LocalWord Nat} {m n : Nat} {q b : E}

/-- Every lane reading the payload has at least one return on the packet.
The specific seat follows from the validated local projections. -/
def Returns (c : Crew Q) (v : LocalWord) :=
  ∀ (p : Packet LocalWord Nat), p.word = v → ∀ d u, p.action = .send d u →
    ∀ k i, i < c.size p.role → 0 < (c.localPulses p k i).length

variable (H : f.Reads c code runs G) (D : c.Indexed f.winner code a.mode s.trace)
  (ring : Recycle a w v r c.roles)

include H D ring

theorem receipt (present : Returns c v)
    (wait : ((f.layout c code G).plan a.mode s.trace).wait w m q)
    {k o} (event : G.ev q = .own t (t,n) k o) :
    0 < m ∧ ∃ j, j < (a.mode v).slots ∧
      ∀ b, ((f.layout c code G).plan a.mode s.trace).arr v (m-1) j b →
        ∃ i u, n < i ∧ (∃ l h, f.thread l h = t ∧ (i,.post v u) ∈ f.marks l h) ∧ Source G t i b := by
  obtain ⟨x,mx,word,phase,⟨par,test⟩,j,i,_,hi,mark,seen⟩ := wait
  have eq : t = f.thread x.role j ∧ n = i := by
    have same := event.symm.trans seen
    simp only [Event.own.injEq,Prod.mk.injEq] at same
    exact ⟨same.1,same.2.1.2⟩
  obtain ⟨rfl,rfl⟩ := eq
  have step := waiting H D mx test hi mark
  have role := Crew.fits.role_lt _ _ (D.fits _ mx)
  obtain ⟨pos,y,my,active,num,rank⟩ := Turn.returned (ring.giveBack _ role) mx
    (by simp [Occurrence.takeFrom,word,test])
  simp only [Occurrence.giveTo,Bool.and_eq_true,beq_iff_eq] at active
  obtain ⟨⟨dest,same⟩,send⟩ := active
  have pay : 0 < y.width := by
    cases hy : y.action with
    | wait => simp [hy] at send
    | send n u =>
      have access := present y.toPacket dest n u hy (f.winner y.role) j (same.symm ▸ hi)
      have pos := List.length_pos_of_mem ((c.participants_mem y.toPacket (f.winner y.role) j 0).mpr
        ⟨same.symm ▸ hi,access⟩)
      rw [Crew.fits.count c _ (D.fits _ my) hy (D.winner _ (same.symm ▸ role))] at pos
      simpa [Stamp.width,hy] using pos
  have jy : j < c.size y.role := same.symm ▸ hi
  obtain ⟨seat,⟨covers,lookup⟩,_⟩ := c.locate f.winner (D.fits _ my)
    (D.winner _ (same.symm ▸ role)) pay jy
      (present _ dest _ _ (D.cert.update my (Stamp.covers.left pay)) _ _ jy)
  have small := D.cert.bounds my covers
  rw [dest] at small
  refine ⟨by omega,seat,small,?_⟩
  rintro b ⟨y',mem,there,age,hit,real⟩
  obtain rfl := D.cert.owner mem my hit covers (there.trans dest.symm) (by omega)
  obtain ⟨l,d,p,h,mark',_,source⟩ := sent H D my (D.cert.update my covers) real
  cases h.symm.trans lookup
  have lt := D.earlier (k := 0) mx (D.waiting mx hi test).2 same.symm rank
  rw [same] at mark' source
  have rel := (Chart.seen H D mx hi).compare step mark' lt
  refine ⟨p,(a.mode v).upd seat,?_,?_,source⟩
  · simpa using rel
  · rw [dest] at mark'
    exact ⟨_,_,rfl,List.mem_of_getElem? mark'⟩

end Lachesis.Flow.Barriers.Chart

/-! ## Project a location in the merged order back to a lane and its record -/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol Prog

variable {Q Th Cta Clu L E R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {f : Chart Th L E} {c : Crew Q} {code : EventList} {T : List (Stamp LocalWord Nat)}
  {t : Th} {n m : Nat} {mode : LocalWord → Mode} {x y : Stamp LocalWord Nat}
  {p q : Pulse} {e : E}

/-- The event can be an issue or a wait. This evidence only names
a particular record and its position in the projected list. -/
structure At (f : Chart Th L E) (c : Crew Q) (code : EventList) (T : List (Stamp LocalWord Nat))
    (t : Th) (n : Nat) (x : Stamp LocalWord Nat) (p : Pulse) : Prop where
  mem : x ∈ T
  place : ∃ i j, i < c.size x.role ∧ j < (c.localPulses x.toPacket (f.winner x.role) i).length ∧
    t = f.thread x.role i ∧ (f.marks x.role i)[c.pos f.winner code x i j]? = some (n,p)

variable (H : f.Reads c code runs G) (D : c.Indexed f.winner code mode T)
include H D

theorem At.compare (here : f.At c code T t n x p) (there : f.At c code T t m y q)
    (lt : x.rank < y.rank) :
    n < m ∨ n = m ∧ ∃ w u, p = .post w u ∧ q = .wait w none := by
  obtain ⟨i,j,hi,hj,rfl,a⟩ := here.place
  obtain ⟨l,b,hl,_,eq,d⟩ := there.place
  obtain ⟨role,rfl⟩ := H.distinct (Crew.fits.role_lt _ _ (D.fits _ here.mem))
    (Crew.fits.role_lt _ _ (D.fits _ there.mem)) hi hl eq
  rw [← role] at d
  exact (seen H D here.mem hi).compare a d (D.earlier here.mem hj role lt)

theorem At.rank_le (here : f.At c code T t n x p) (there : f.At c code T t m y q)
    (lt : n < m) : x.rank ≤ y.rank := by
  by_contra! h
  exact (there.compare H D here h).elim (by omega) (by rintro ⟨_,_⟩; omega)

theorem At.prior {P : Prog Th Cta Clu L R}
    (B : P.ExecutesUpTo runs G) (here : f.At c code T t n x p)
    {k o} (ev : G.ev e = .own t (t,n) k o)
    (my : y ∈ T) (hy : y.Prior x) :
    ∃ b, ((f.layout c code G).plan mode T).wait y.word y.phase b ∧ G.po b e := by
  obtain ⟨i,j,hi,_,rfl,a⟩ := here.place
  obtain ⟨b,ret,po,_⟩ := Chart.prior H D B my hy hi a ev
  exact ⟨b,⟨y,my,rfl,rfl,hy.waits,ret⟩,po⟩

theorem waiting_at {w k o} (ret : ((f.layout c code G).plan mode T).wait w m e)
    (ev : G.ev e = .own t (t,n) k o) :
    ∃ x bit, x.word = w ∧ x.phase = m ∧ x.action = .wait bit ∧ f.At c code T t n x (.wait w bit) := by
  obtain ⟨x,mx,rfl,rfl,⟨b,hb⟩,i,j,_,hi,mark,present⟩ := ret
  have eq := ev.symm.trans present
  simp only [Event.own.injEq,Prod.mk.injEq] at eq
  refine ⟨x,b,rfl,rfl,hb,mx,i,0,hi,(D.waiting mx hi hb).2,eq.1,?_⟩
  rw [eq.2.1.2]
  exact waiting H D mx hb hi mark

theorem sending_at {w k} (arr : ((f.layout c code G).plan mode T).arr w m k e) :
    ∃ x t n, x.word = w ∧ x.phase = m ∧ x.covers k ∧
      f.At c code T t n x (.post w ((mode w).upd k)) ∧ Source G t n e := by
  obtain ⟨x,mx,rfl,rfl,cov,send⟩ := arr
  obtain ⟨i,j,n,h,mark,_,source⟩ := sent H D mx (D.cert.update mx cov) send
  have bounds := c.local_hit _ h
  exact ⟨x,_,_,rfl,rfl,cov,⟨mx,i,j,bounds.1,bounds.2,rfl,mark⟩,source⟩

end Lachesis.Flow.Barriers.Chart

/-!
## Prior receives at a producer

A location on the designated seat has already seen the preceding
generations on either word. For a single elected issuer all generations
of this stream occur in the same lane, even though its identity is unknown.
-/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol Prog

variable {Q R Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {c : Crew Q} {a : Schedule R LocalWord Nat} {s : Script a} {code : EventList}
  {w v : LocalWord} {r : Nat} {f : Chart Th L E} {t : Th} {n m k : Nat}

def Elected (c : Crew Q) (w : LocalWord) (u : Upd) : Prop :=
  ∀ r i n, (c.lane r i false).seats w n u = 0

def Contribution (f : Chart Th L E) (c : Crew Q) (code : EventList) (s : Script a)
    (w : LocalWord) (k m : Nat) (t : Th) (n : Nat) : Prop :=
  ∃ x, x.word = w ∧ x.phase = m ∧ x.covers k ∧
    f.At c code s.trace t n x (.post w ((a.mode w).upd k))

variable (H : f.Reads c code runs G) (D : c.Indexed f.winner code a.mode s.trace)
  (ring : Recycle a w v r c.roles)

include D ring
omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
theorem Contribution.owner (fixed : Elected c w ((a.mode w).upd k))
    (send : f.Contribution c code s w k m t n) : t = f.thread r (f.winner r) := by
  obtain ⟨x,word,_,cov,atX⟩ := send
  have role := ring.origin atX.mem word cov.positive
  have action := D.cert.update atX.mem cov
  obtain ⟨i,j,hi,hj,rfl,_⟩ := atX.place
  have eq : i = f.winner x.role := by
    by_contra ne
    simp [Crew.localPulses,project,D.role atX.mem hi,action,word] at hj
    rw [show (i == f.winner x.role) = false from by simpa using ne,fixed] at hj
    omega
  rw [eq,role]

include H
theorem Contribution.receives {U : Type} {P : Prog Th Cta Clu L U}
    (B : P.ExecutesUpTo runs G) (send : f.Contribution c code s w k m t n)
    {e i o} (ev : G.ev e = .own t (t,n) i o) (pos : 0 < m) :
    let p := (f.layout c code G).plan a.mode s.trace
    (∃ q, p.wait w m q ∧ G.po q e) ∧ ∃ q, p.wait v m q ∧ G.po q e := by
  intro p
  obtain ⟨x,word,phase,cov,atX⟩ := send
  have role := ring.origin atX.mem word cov.positive
  have post : (Occurrence.giveTo w r).sees x.toPacket := by
    simp [Occurrence.giveTo,word,role,D.cert.update atX.mem cov]
  have recv (v : LocalWord) (lag : Nat) (ok : ∀ q, Turn.before a w v r lag q) :
      ∃ q, p.wait v m q ∧ G.po q e := by
    obtain ⟨y,my,seen,age,rank⟩ := (Turn.preceding ok atX.mem post).2 (by omega)
    simp only [Occurrence.takeFrom,Bool.and_eq_true,beq_iff_eq] at seen
    obtain ⟨⟨dest,same⟩,wait⟩ := seen
    have waits : y.waits := by
      cases h : y.action with
      | send => simp [h] at wait
      | wait _ => exact ⟨_,h⟩
    obtain ⟨q,ret,po⟩ := At.prior H D B atX ev my ⟨waits,same.trans role.symm,rank⟩
    rw [dest,age,phase] at ret
    exact ⟨_,ret,po⟩
  exact ⟨recv _ _ ring.reuse,recv _ _ ring.receive⟩

end Lachesis.Flow.Barriers.Chart

/-!
## A wait between successive posts

Both posts have the same local count at their generation. The ordinary
acquire between them increments it once. This proves the generation of
the tested value without assuming that the physical counter is exact.
-/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol

variable {Q R Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {c : Crew Q} {a : Schedule R LocalWord Nat} {s : Script a} {code : EventList}
  {w v : LocalWord} {r : Nat} {f : Chart Th L E} {t : Th} {n j m k l : Nat}
  (H : f.Reads c code runs G) (D : c.Indexed f.winner code a.mode s.trace)
  (ring : Recycle a w v r c.roles)

include D ring in

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
private theorem numbered {x : Stamp LocalWord Nat}
    (word : x.word = w) (cov : x.covers k) (mem : x ∈ s.trace) :
    (Occurrence.takeFrom w r).time s x.rank = x.phase := by
  have role := ring.origin mem word cov.positive
  have post : (Occurrence.giveTo w r).sees x.toPacket := by
    simp [Occurrence.giveTo,word,role,D.cert.update mem cov]
  exact (Turn.preceding ring.reuse mem post).1

include H D ring

theorem Contribution.before (first : f.Contribution c code s w k m t n) (last : f.Contribution c code s w k l t j)
    (lt : m < l) : n < j := by
  obtain ⟨x,one,rfl,cov,xh⟩ := first
  obtain ⟨y,two,rfl,cov',yh⟩ := last
  have hr := numbered D ring one cov xh.mem
  have hs := numbered D ring two cov' yh.mem
  have earlier : x.rank < y.rank := (Occurrence.takeFrom w r).earlier s (by omega)
  simpa using xh.compare H D yh earlier

/-- A subsequent wait covers this post. If the lane posts again in
the next phase, an intervening wait covers exactly through this post. -/
theorem Contribution.after (first : f.Contribution c code s w k m t n)
    {q b i o} (ret : ((f.layout c code G).plan a.mode s.trace).wait w l q)
    (ev : G.ev q = .own t (t,b) i o) (lo : n < b) :
    m < l ∧ ∀ {j}, f.Contribution c code s w k (m+1) t j → b < j → l = m+1 := by
  obtain ⟨x,one,eq,cov,xh⟩ := first
  obtain ⟨z,bit,word,age,test,zh⟩ := waiting_at H D ret ev
  have role := ring.origin xh.mem one cov.positive
  have same : z.role = r := by
    obtain ⟨i,_,hi,_,atZ,_⟩ := zh.place
    obtain ⟨j,_,hj,_,atX,_⟩ := xh.place
    exact (H.distinct (Crew.fits.role_lt _ _ (D.fits _ zh.mem))
      (Crew.fits.role_lt _ _ (D.fits _ xh.mem)) hi hj (atZ.symm.trans atX)).1.trans role
  let time := Occurrence.takeFrom w r
  have hit : time.sees z.toPacket := by simp [time,Occurrence.takeFrom,word,same,test]
  have a1 := numbered D ring one cov xh.mem
  have a3 := (Turn.returned (ring.giveBack r (same ▸ Crew.fits.role_lt _ _ (D.fits _ zh.mem))) zh.mem hit).1
  have le := time.monotone s (xh.rank_le H D zh lo)
  dsimp only [time] at le
  refine ⟨by omega,?_⟩
  intro j last hi
  obtain ⟨y,two,eq',cov',yh⟩ := last
  have a2 := numbered D ring two cov' yh.mem
  have ne : z.rank ≠ y.rank := by
    intro he
    cases D.same zh.mem yh.mem he
    cases test.symm.trans (D.cert.update yh.mem cov')
  have ge := time.monotone s (lt_of_le_of_ne (zh.rank_le H D yh hi) ne)
  rw [time.step s zh.mem, hit,Bool.toNat_true] at ge
  dsimp only [time] at ge
  omega

end Lachesis.Flow.Barriers.Chart

/-!
## Read a generation number from the lane's own records

The rank in the arbitrarily merged script disappears. A simultaneous
named post and return counts as a single wait. Earlier waits are in
strictly earlier records, even for such a dual action.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

def waitsOn (w : LocalWord) : Pulse → Bool
  | .wait b _ => b == w
  | _ => false

def tally (w : LocalWord) (n : Nat) (v : List (Nat × Pulse)) :=
  (v.filter fun p => p.1 < n && waitsOn w p.2).length

theorem Observed.tally_at {v xs i n p} (h : Observed v xs) (w : LocalWord)
    (pos : v[i]? = some (n,p)) :
    tally w n v = ((xs.take i).filter (waitsOn w)).length := by
  let count (p : Nat × Pulse) := p.1 < n && waitsOn w p.2
  have earlier : (v.take i).filter count = (v.take i).filter (waitsOn w ∘ Prod.snd) := by
    apply List.filter_congr
    rintro ⟨j,b⟩ mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_take] at hk
    split at hk
    · rename_i lt
      rcases h.compare hk pos lt with first|⟨_,_,_,rfl,_⟩
      · simp [count,first]
      simp [count,waitsOn]
    contradiction
  have later : (v.drop i).filter count = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨j,b⟩ mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop] at hk
    have le : n ≤ j := by
      cases k with
      | zero =>
        cases pos.symm.trans hk
        exact le_rfl
      | succ k => rcases h.compare pos hk (by omega) with lt|⟨eq,_⟩ <;> omega
    simp [count,show ¬j < n by omega]
  obtain ⟨rest,rfl⟩ := h.agrees
  have len : i ≤ (v.map Prod.snd).length := by simpa using (List.getElem?_eq_some_iff.mp pos).1.le
  change (v.filter count).length = _
  rw [← List.take_append_drop i v,List.filter_append,earlier,later,List.append_nil,List.take_append_drop,
    List.take_append_of_le_length len,← List.map_take,List.filter_map,List.length_map]

theorem Observed.current {v : List (Nat × Pulse)} {xs} {i n : Nat} {w : LocalWord} {bit : Option Bool} (h : Observed v xs)
    (pos : v[i]? = some (n,.wait w bit)) :
    tally w (n+1) v = tally w n v + 1 := by
  have after : ∀ z ∈ v.drop (i+1), n < z.1 := by
    rintro ⟨m,p⟩ hm
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_drop] at hk
    exact (h.compare pos hk (by omega)).resolve_right (by simp)
  let sees (k : Nat) (p : Nat × Pulse) := decide (p.1 < k) && waitsOn w p.2
  have earlier : (v.take i).filter (sees (n+1)) = (v.take i).filter (sees n) := by
    apply List.filter_congr
    rintro ⟨j,p⟩ mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_take] at hk
    split at hk
    · rcases h.compare hk pos (by assumption) with lt | ⟨_,_,_,rfl,_⟩
      · simp [sees,lt,Nat.lt_succ_of_lt lt]
      simp [sees,waitsOn]
    contradiction
  have later {k} (le : k ≤ n+1) : (v.drop (i+1)).filter (sees k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z mem
    simp [sees,not_lt.mpr (le.trans (after z mem))]
  have drop := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp pos).1
  rw [(List.getElem?_eq_some_iff.mp pos).2] at drop
  change (v.filter (sees (n+1))).length = (v.filter (sees n)).length + 1
  rw [← List.take_append_drop i v,List.filter_append,List.filter_append,drop,
    List.filter_cons,List.filter_cons,earlier,later le_rfl,later (Nat.le_succ n)]
  simp [sees,waitsOn]

namespace Crew

variable {Q : Type} {c : Crew Q} {code : EventList} {win : Nat → Nat} {a i : Nat}

private theorem number (word : LocalWord)
    (role : (c.lane a i (i == win a)).role = a) :
    ((code.flatMap (c.portion win a i)).filter (waitsOn word)).length =
      (code.map fun p => ((Occurrence.takeFrom word a).sees p).toNat).sum := by
  induction code with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    simp only [portion,project,role,Occurrence.takeFrom]
    cases act : p.action with
    | wait bit =>
      by_cases hr : p.role = a
      · cases hw : (p.word == word) <;> simp [hr,act,waitsOn,hw]
      simp [hr,show (p.role == a) = false by simp [hr]]
    | send n u =>
      by_cases hr : p.role = a
      · simp [hr,act,waitsOn]
      simp [hr]

theorem waits_at {mode T x n p} {v : List (Nat × Pulse)}
    (D : c.Indexed win code mode T)
    (hx : x ∈ T) (hi : i < c.size x.role)
    (seen : Observed v (code.flatMap (c.portion win x.role i)))
    (atX : v[c.pos win code x i 0]? = some (n,p)) (word : LocalWord) :
    tally word n v =
      ((code.take x.rank).map fun p => ((Occurrence.takeFrom word x.role).sees p).toNat).sum := by
  rw [seen.tally_at word atX]
  have eq := congrArg (List.flatMap (c.portion win x.role i)) (List.take_append_drop x.rank code)
  rw [List.flatMap_append] at eq
  rw [← eq, pos, Nat.add_zero, offset,List.take_left]
  exact number word (D.role hx hi)

end Crew

theorem Chart.ordinal {Q R Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
    {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
    {c : Crew Q} {a : Schedule R LocalWord Nat} {s : Script a} {code : EventList}
    {w v : LocalWord} {r : Nat} {f : Chart Th L E} {t : Th} {n m k : Nat} {q : E} {o : Ev L}
    (H : f.Reads c code runs G) (D : c.Indexed f.winner code a.mode s.trace)
    (ring : Recycle a w v r c.roles)
    (wait : ((f.layout c code G).plan a.mode s.trace).wait w m q)
    (event : G.ev q = .own t (t,n) k o) :
    ∃ j i, t = f.thread j i ∧ m = tally w (n+1) (f.marks j i) := by
  obtain ⟨x,mx,word,phase,⟨par,test⟩,j,i,_,hi,mark,seen⟩ := wait
  have eq := event.symm.trans seen
  simp only [Event.own.injEq,Prod.mk.injEq] at eq
  have role := Crew.fits.role_lt _ _ (D.fits _ mx)
  have pos := (Turn.returned (ring.giveBack _ role) mx (by simp [Occurrence.takeFrom,word,test])).1
  refine ⟨_,_,eq.1,?_⟩
  have atW := Chart.waiting H D mx test hi mark
  rw [eq.2.1.2,← word,(Chart.seen H D mx hi).current atW,word,Crew.waits_at D mx hi (Chart.seen H D mx hi) mark,← phase,pos,D.eq.symm]
  rfl

end Lachesis.Flow.Barriers
