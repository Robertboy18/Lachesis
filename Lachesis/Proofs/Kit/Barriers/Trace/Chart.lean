import Proofs.Kit.Barriers.Program.Calls
import Proofs.Kit.Barriers.Phase.Realize
import Proofs.Kit.Protocol.Prefix

/-!
# From individual instruction occurrences to a plan

An event is identified by the actual thread and instruction record.
A contact in a lane may have no present event on a stall restriction.
The lane's projection associates the contact with a packet, phase,
and (for contributions) position in the phase.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

structure ReadAt (L : Type) where
  stage : Nat
  fp : List L
  scope : Scope
  test : Cond
  value : Val

def ReadAt.access {L : Type} (r : ReadAt L) : Op Empty .thread :=
  .read (.strong .acquire r.scope) (.wait r.test) r.value

structure Chart (Th L E : Type) where
  thread : Nat → Nat → Th
  winner : Nat → Nat
  marks : Nat → Nat → List (Nat × Pulse)
  post : Th → Nat → Option E
  acquire : Th → Nat → ReadAt L

namespace Chart

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {mode : LocalWord → Mode}
  {T : List (Stamp LocalWord Nat)} {x q : Stamp LocalWord Nat} {i j k n : Nat} {a : E}

variable (f : Chart Th L E) (c : Crew Q) (code : EventList)

def present {U : Type} (G : Exec (ids Th Cta Clu L) U) (t : Th) (n : Nat) (a : U) : Prop :=
  let r := f.acquire t n
  G.ev a = .own t (t,n) r.stage (.acc ⟨r.fp,r.access⟩)

def layout (G : Exec (ids Th Cta Clu L) E) : Layout LocalWord Nat E where
  send x k := do
    let (i,j) ← c.lookup f.winner x k
    let (n,_) ← (f.marks x.role i)[c.pos f.winner code x i j]?
    f.post (f.thread x.role i) n
  wait x a := ∃ i n u, i < c.size x.role ∧
    (f.marks x.role i)[c.pos f.winner code x i 0]? = some (n,u) ∧ f.present G (f.thread x.role i) n a

/-- An own event or a unit access of the corresponding issue. -/
def Source (G : Exec (ids Th Cta Clu L) E) (t : Th) (n : Nat) (a : E) : Prop :=
  ∃ b k o, G.ev b = .own t (t,n) k o ∧ (a = b ∨ G.issueOf a = some b)

theorem Source.unique {t t' n n'} (h : Source G t n a) (h' : Source G t' n' a) :
    t = t' ∧ n = n' := by
  obtain ⟨b,k,o,hb,r⟩ := h
  obtain ⟨d,l,p,hd,s⟩ := h'
  have : b = d := by
    rcases r with rfl | r <;> rcases s with rfl | s
    · rfl
    · simp [Exec.issueOf,hb] at s
    · simp [Exec.issueOf,hd] at r
    · exact Option.some.inj (r.symm.trans s)
  subst d
  have := hb.symm.trans hd
  simp only [Event.own.injEq,Prod.mk.injEq] at this
  exact ⟨this.1,this.2.1.2⟩

/-- What a kernel knows from the classified occurrences of each local
instruction, independently of any phase or supply rank. -/
structure Reads (runs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E) : Prop where
  winner : ∀ r, r < c.roles → f.winner r < c.size r
  distinct : ∀ {r s i j}, r < c.roles → s < c.roles → i < c.size r → j < c.size s →
    f.thread r i = f.thread s j → r = s ∧ i = j
  lane : ∀ {r i}, r < c.roles → i < c.size r →
    Observed (f.marks r i) (code.flatMap (c.portion f.winner r i))
  posts : ∀ {r i n w u a}, (n,.post w u) ∈ f.marks r i → f.post (f.thread r i) n = some a →
    Update G a u ∧ Source G (f.thread r i) n a
  waits : ∀ {r i n w t}, (n,.wait w t) ∈ f.marks r i →
    let s := f.thread r i
    let v := f.acquire s n
    ownAt runs s n v.stage 0 = some (.acc ⟨v.fp,v.access⟩) ∧ ∀ b, t = some b → v.test = .parity b
  named : ∀ {r i n w b}, (n,.wait w none) ∈ f.marks r i → f.present G (f.thread r i) n b →
    ∃ a, f.post (f.thread r i) n = some a ∧ G.Cause a b ∧
      (f.acquire (f.thread r i) n).test = .past (G.rv a).phase

/-- Any event actually updating a phase word is seen in some chart.
The role, lane and record suffice to recover the global seat. -/
def supplies (a : E) : Prop :=
  ∃ r i n w u, r < c.roles ∧ i < c.size r ∧ (n,.post w u) ∈ f.marks r i ∧
    f.post (f.thread r i) n = some a

variable {f c code}

theorem present.acquired {U : Type} {f : Chart Th L U} {t : Th} {b : Cond} (he : f.present G t n a)
    (ht : (f.acquire t n).test = b) : Acquire G a b := by
  subst b
  exact ⟨_,_,_,_,_,_,he⟩

variable (H : f.Reads c code runs G) (D : c.Indexed f.winner code mode T)
include H D

theorem seen (hx : x ∈ T) (hi : i < c.size x.role) :
    Observed (f.marks x.role i) (code.flatMap (c.portion f.winner x.role i)) :=
  H.lane (Crew.fits.role_lt _ _ (D.fits _ hx)) hi

theorem covered (h : f.supplies c a) :
    ∃ w m k, ((f.layout c code G).plan mode T).arr w m k a := by
  obtain ⟨r,i,n,w,u,hr,hi,hm,hp⟩ := h
  obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨x,hx,rfl,hw,j,hj,rfl⟩ :=
    D.from_post hr hi ((H.lane hr hi).get hs)
  obtain ⟨k,⟨hk,hit⟩,_⟩ := c.locate _ (D.fits _ hx) (H.winner _ hr) hw hi hj
  exact ⟨_,_,k,x,hx,rfl,rfl,hk,by simp [layout,hit,hs,hp]⟩

theorem sent {v u} (hx : x ∈ T) (hs : x.action = .send v u)
    (he : (f.layout c code G).send x k = some a) :
    ∃ i j n, c.lookup f.winner x k = some (i,j) ∧
    (f.marks x.role i)[c.pos f.winner code x i j]? = some (n,.post x.word u) ∧
    Update G a u ∧ Source G (f.thread x.role i) n a := by
  simp only [layout,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
  obtain ⟨⟨i,j⟩,hl,⟨n,p⟩,hm,hp⟩ := he
  have h := c.local_hit _ hl
  obtain rfl := Option.some.inj (((seen H D hx h.1).get hm).symm.trans (D.sending hx h.1 hs h.2))
  exact ⟨i,j,n,hl,hm,H.posts (List.mem_of_getElem? hm) hp⟩

theorem waiting {p t} (hx : x ∈ T) (hs : x.action = .wait t) (hi : i < c.size x.role)
    (hm : (f.marks x.role i)[c.pos f.winner code x i 0]? = some (n,p)) :
    (f.marks x.role i)[c.pos f.winner code x i 0]? = some (n,.wait x.word t) := by
  obtain rfl := Option.some.inj (((seen H D hx hi).get hm).symm.trans (D.waiting hx hi hs).1)
  exact hm

theorem prior (B : P.ExecutesUpTo runs G) {p s o b} (hq : q ∈ T) (hp : q.Prior x)
    (hi : i < c.size x.role)
    (hm : (f.marks x.role i)[c.pos f.winner code x i j]? = some (n,p))
    (he : G.ev b = .own (f.thread x.role i) (f.thread x.role i,n) s o) :
    ∃ r, (f.layout c code G).wait q r ∧ G.po r b ∧ G.Before r b := by
  obtain ⟨t,ht⟩ := hp.waits
  have hi' : i < c.size q.role := hp.role.symm ▸ hi
  obtain ⟨hpos,hb⟩ := D.waiting hq hi' ht
  rw [← hp.role] at hm he
  obtain ⟨m,ha,lt⟩ := (seen H D hq hi').prior hm (D.earlier hq hb hp.role hp.before) hpos
  have hr := (H.waits (List.mem_of_getElem? ha)).1
  obtain ⟨e,h⟩ := B.acquire_before he (.inl lt) hr rfl rfl
  have po := B.order h he (.inl lt)
  refine ⟨e,⟨i,m,_,hi',ha,h⟩,po,.single (.inl (.inl ⟨.inl ?_,po,.inl ?_⟩))⟩
  · simp [Exec.blocks,Exec.acc?,h,ReadAt.access,Op.blocks]
  · simp [Exec.acq,Exec.acc?,h,ReadAt.access,Op.acq]

/-- Recover the very seat issued by the same record as a named wait.
Its acquire can still be pending and absent from the execution. -/
theorem ticket (hq : q ∈ T) (hi : i < c.size q.role) (ht : q.action = .wait none)
    (prev : Stamp.Previous T x q)
    (hw : (f.marks q.role i)[c.pos f.winner code q i 0]? = some (n,.wait q.word none))
    (hp : f.post (f.thread q.role i) n = some a) :
    ∃ k, x.covers k ∧ (f.layout c code G).send x k = some a := by
  obtain ⟨j,hj,eq⟩ := D.named hq hi ht prev
  obtain ⟨m,u,eq',hu⟩ := (seen H D hq hi).paired _ _ _ hw
  obtain rfl := Nat.add_right_cancel (eq'.trans eq.symm)
  have hf := D.fits _ prev.member
  obtain ⟨k,⟨hk,hl⟩,_⟩ := c.locate _ hf (H.winner _ (Crew.fits.role_lt _ _ hf))
    prev.nonempty (prev.role.symm ▸ hi) hj
  exact ⟨k,hk,by simp [layout,hl,prev.role,hu,hp]⟩

theorem accounts [Finite Th] (B : P.ExecutesUpTo runs G) (valid : ∀ w, (mode w).Valid) :
    (f.layout c code G).Accounts mode T G := by
  refine ⟨B.finite_noninitial,valid,?_,?_,?_,?_,?_,?_⟩
  · intro x y k l a hx hy _ hk hl he he'
    obtain ⟨i,j,n,hi,hm,_,hs⟩ := sent H D hx (D.cert.update hx hk) he
    obtain ⟨i',j',n',hi',hm',_,hs'⟩ := sent H D hy (D.cert.update hy hl) he'
    obtain ⟨ht,rfl⟩ := hs.unique hs'
    have h := c.local_hit _ hi
    have h' := c.local_hit _ hi'
    obtain ⟨hr,rfl⟩ := H.distinct (Crew.fits.role_lt _ _ (D.fits _ hx))
      (Crew.fits.role_lt _ _ (D.fits _ hy)) h.1 h'.1 ht
    rw [← hr] at hm'
    have eq := (seen H D hx h.1).position hm hm'
    obtain ⟨rfl,rfl⟩ := D.unique hx hy h.2 h'.2 hr eq
    exact ⟨rfl,c.distinct _ hk hl hi hi'⟩
  · intro x k a n u hx _ hs he
    obtain ⟨_,_,_,_,_,h,_⟩ := sent H D hx hs he
    exact h
  · rintro x b t hx ht ⟨i,n,p,hi,hm,he⟩
    have hw := waiting H D hx ht hi hm
    exact he.acquired ((H.waits (List.mem_of_getElem? hw)).2 t rfl)
  · rintro q x b hq ht ⟨i,n,p,hi,hm,he⟩ prev
    have hw := waiting H D hq ht hi hm
    obtain ⟨a,hp,hc,hv⟩ := H.named (List.mem_of_getElem? hw) he
    obtain ⟨k,hk,hit⟩ := ticket H D hq hi ht prev hw hp
    exact ⟨k,a,hk,hit,hc,he.acquired hv⟩
  · intro x q k a hx hq hpr hk he
    obtain ⟨i,j,n,hl,hm,_,b,s,o,hb,h⟩ := sent H D hx (D.cert.update hx hk) he
    obtain ⟨r,hr,_,hb'⟩ := prior H D B hq hpr (c.local_hit _ hl).1 hm hb
    refine ⟨r,hr,?_⟩
    rcases h with rfl | h
    · exact hb'
    · exact hb'.tail (.inl (.inr (.inl h)))
  · rintro x q b _ hq hpr _ ⟨i,n,p,hi,hm,he⟩
    obtain ⟨a,ha,po,_⟩ := prior H D B hq hpr hi hm he
    exact ⟨a,ha,po⟩

end Chart

end Lachesis.Flow.Barriers

/-!
## Binding local records to the schedule

The full trace also has to capture every actual mbarrier update. The
program supplies the issuing occurrence in one lane. Its seat and phase
are then obtained from the projection. At a stall use the restriction's
records and the same proof of local correspondence.
-/

namespace Lachesis.Flow.Barriers.Description.Evidence

open Exec.Protocol Front

variable {Q : Type} [DecidableEq Q]
  {s : Description Q} {d : KDecoded} {g : Schedule Q LocalWord Nat}
  (h : s.Evidence d g)

include h

theorem fits {T : List (Stamp LocalWord Nat)} (path : g.Path g.start (T.map Stamp.toPacket))
    (x) (hx : x ∈ T) : s.crew.fits x.toPacket := by
  obtain ⟨_,he,_,ok⟩ := h.certified path
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (he.symm ▸ List.mem_map_of_mem (f := Stamp.toPacket) hx)
  exact eq ▸ ok y hy

theorem indexed {T : List (Stamp LocalWord Nat)} {code} (path : g.Path g.start code)
    (he : T.map Stamp.toPacket = code) (cert : Stamp.Checked g.mode T)
    {win} (hw : ∀ a, a < s.crew.roles → win a < s.crew.size a) :
    s.crew.Indexed win code g.mode T :=
  ⟨cert,he,h.groups,h.fits (he.symm ▸ path),hw⟩

end Lachesis.Flow.Barriers.Description.Evidence
