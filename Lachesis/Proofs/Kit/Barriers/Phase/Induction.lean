import Proofs.Kit.Barriers.Phase.Seats

/-!
# The arrival of a named test

A ticket remembers the last post of its role. The roll of its word
turns it into the evidence for the acquiring half of a named sync.
A second roll, or intervening action of this role, invalidates it.
-/

namespace Lachesis.Exec.Protocol.History.Links

variable {W A : Type} [DecidableEq W] [DecidableEq A] {mode : W → Mode}
  {s : History W A} {b : Board W A} {x : Stamp W A}

private theorem extend (h : s.Links) (seats : Seats mode s) (ht : x.rank = s.log.length)
    (changed : ∀ t ∈ b.tickets, (0 < x.width ∧ t = ⟨x.word,x.role,false⟩) ∨ t ∈ s.board.forget x.role)
    (tag : x.action = .wait none → ⟨x.word,x.role,true⟩ ∈ s.board.tickets)
    (hm : x.phase = s.count x.word) : (s.extend x b).Links := by
  constructor
  · intro t hmem
    rcases changed t hmem with ⟨hw,rfl⟩ | keep
    · refine ⟨x,last,hw,rfl,rfl,hm,?_⟩
      intro y hy _
      rcases mem_extend.mp hy with hy | rfl
      · exact le_of_lt ((seats.past y hy).1.trans_eq ht.symm)
      exact le_rfl
    obtain ⟨htk,hne⟩ := List.mem_filter.mp keep
    obtain ⟨y,hy,hw,he,hr,hp,top⟩ := h.held t htk
    refine ⟨y,old hy,hw,he,hr,hp,?_⟩
    intro z hz hr'
    rcases mem_extend.mp hz with hz | rfl
    · exact top z hz hr'
    simp [hr'] at hne
  intro q hq ha
  rcases mem_extend.mp hq with prior | rfl
  · obtain ⟨y,prev,hphase⟩ := h.named prior ha
    refine ⟨y,⟨old prev.member,prev.nonempty,prev.word,prev.role,prev.earlier,?_⟩, hphase⟩
    intro z hz hr lt
    rcases mem_extend.mp hz with hz | rfl
    · exact prev.last z hz hr lt
    have := (seats.past q prior).1
    omega
  obtain ⟨y,hy,hw,he,hr,hp,top⟩ := h.held _ (tag ha)
  refine ⟨y,⟨old hy,hw,he,hr,(seats.past _ hy).1.trans_eq ht.symm,?_⟩,hm.trans hp.symm⟩
  intro z hz hr lt
  rcases mem_extend.mp hz with hz | rfl
  · exact top z hz hr
  exact (lt_irrefl _ lt).elim

theorem acquire (h : s.Links) (seats : Seats mode s) (ht : x.rank = s.log.length)
    (tag : x.action = .wait none → ⟨x.word,x.role,true⟩ ∈ s.board.tickets)
    (hm : x.phase = s.count x.word) : (s.extend x (s.board.acquire x.word x.role)).Links :=
  h.extend seats ht (fun _ h => .inr h) tag hm

theorem post (h : s.Links) (seats : Seats mode s) (ht : x.rank = s.log.length)
    (hw : 0 < x.width) (hm : x.phase = s.count x.word) (n : Nat) :
    (s.extend x (s.board.occupy x.word x.role n)).Links :=
  h.extend seats ht (fun _ h => (List.mem_cons.mp h).imp (fun he => ⟨hw,he⟩) id)
    (fun he => by simp [Stamp.width,he] at hw) hm

omit [DecidableEq A] in
theorem advance (h : s.Links) (w : W) : (s.advance w).Links := by
  refine ⟨?_,h.named⟩
  intro t ht
  obtain ⟨p,hp,htr⟩ := List.mem_filterMap.mp ht
  obtain ⟨x,hx,hw,he,hr,hph,top⟩ := h.held p hp
  by_cases eq : p.word = w
  · cases hdone : p.complete with
    | true => simp [eq,hdone] at htr
    | false =>
      simp [eq,hdone] at htr
      subst t
      refine ⟨x,hx,hw,he.trans eq,hr,?_,top⟩
      simpa [History.advance,eq,hdone] using congrArg Nat.succ hph
  simp [eq] at htr
  subst t
  exact ⟨x,hx,hw,he,hr,by simpa [History.advance,eq] using hph,top⟩

end Lachesis.Exec.Protocol.History.Links

/-! ## Accumulating and retiring evidence of prior waits -/

namespace Lachesis.Exec.Protocol.History

variable {W A : Type} [DecidableEq W] [DecidableEq A] {mode : W → Mode}
  {s : History W A} {x q : Stamp W A} {b : Board W A} {p : ReturnPath W A} {w : W}

namespace Evidence

omit [DecidableEq W] [DecidableEq A] in
theorem weaken (h : s.Evidence q p) : (s.extend x b).Evidence q p := by
  refine ⟨h.word,h.role,h.current,?_,?_,?_⟩
  · intro a ha y he ht
    simp only [extend, List.length_append, List.length_singleton] at ht
    exact (h.known a ha y he (by omega)).mono old
  · intro w hw
    obtain ⟨y,hy,he,hn,hc,hp⟩ := h.carried w hw
    exact ⟨y,old hy,he,hn,hc,hp.mono old⟩
  · intro w hw
    obtain ⟨y,hy,he,hn,hc,hp⟩ := h.released w hw
    exact ⟨y,old hy,he,hn,hc,hp.mono old⟩

omit [DecidableEq W] [DecidableEq A] in
theorem start (ht : x.rank = s.log.length) (hm : x.phase = s.count x.word) (hx : x.waits) :
    (s.extend x b).Evidence x ⟨x.word,x.role,{x.role},∅,∅⟩ := by
  refine ⟨rfl,rfl,hm,?_,by simp,by simp⟩
  intro a ha y he hy
  simp only [Finset.mem_singleton] at ha
  simp only [extend, List.length_append, List.length_singleton] at hy
  exact .direct ⟨hx, (he.trans ha).symm, by omega⟩

theorem learn (h : s.Evidence q p) (ht : x.rank = s.log.length)
    (hm : x.phase = s.count x.word) (hx : x.waits) :
    (s.extend x b).Evidence q (p.learn x.word x.role) := by
  have h' := h.weaken (x := x) (b := b)
  refine ⟨h.word,h.role,h.current,?_,h'.carried,h'.released⟩
  intro a ha y he hy
  by_cases hmem : a ∈ p.known
  · exact h'.known a hmem y he hy
  simp only [ReturnPath.learn] at ha
  split at ha
  · rename_i hw
    have he' := (Finset.mem_insert.mp ha).resolve_right hmem
    obtain ⟨z,hz,hword,hpos,hphase,hpath⟩ := h.released x.word hw
    simp only [extend, List.length_append, List.length_singleton] at hy
    exact .via last ⟨hx, (he.trans he').symm, by omega⟩ (old hz) hpos hword
      (hphase.trans_eq hm.symm) (hpath.mono old)
  contradiction

theorem carry (h : s.Evidence q p) (ht : x.rank = s.log.length)
    (hm : x.phase = s.count x.word) (hx : 0 < x.width) :
    (s.extend x b).Evidence q (p.carry x.word x.role) := by
  have h' := h.weaken (x := x) (b := b)
  refine ⟨h.word,h.role,h.current,h'.known,?_,h'.released⟩
  intro u hu
  by_cases hmem : u ∈ p.carried
  · exact h'.carried u hmem
  simp only [ReturnPath.carry] at hu
  split at hu
  · rename_i ha
    have eq := (Finset.mem_insert.mp hu).resolve_right hmem
    subst u
    refine ⟨x,last,rfl,hx,?_,(h.known _ ha x rfl (le_of_eq ht.symm)).mono old⟩
    intro eq
    rw [hm,eq,← h.current]
  contradiction

omit [DecidableEq A] in
theorem publish (h : s.Evidence q p) (seats : Seats mode s) (hne : p.word ≠ w) :
    (s.advance w).Evidence q (p.publish w) := by
  refine ⟨h.word,h.role,?_,h.known,h.carried,?_⟩
  · have neq : q.word ≠ w := h.word ▸ hne
    simpa [advance,neq] using h.current
  intro u hu
  by_cases hmem : u ∈ p.released
  · obtain ⟨z,hz,he,hn,hp,hpath⟩ := h.released u hmem
    refine ⟨z,hz,he,hn,?_,hpath⟩
    simp only [advance]
    split <;> omega
  simp only [ReturnPath.publish] at hu
  split at hu
  · rename_i hc
    have eq := (Finset.mem_insert.mp hu).resolve_right hmem
    subst u
    obtain ⟨z,hz,he,hn,_,hpath⟩ := h.carried w hc
    have hp := (seats.past z hz).2
    rw [he] at hp
    exact ⟨z,hz,he,hn,by simpa [advance] using Nat.lt_succ_of_le hp,hpath⟩
  contradiction

omit [DecidableEq W] [DecidableEq A] in
theorem finish (h : s.Evidence q p) (hw : p.word ∈ p.carried) : Stamp.Guarded s.log q := by
  obtain ⟨y,hy,he,hn,hp,hpath⟩ := h.carried p.word hw
  exact ⟨y,hy,he.trans h.word,hp h.word,hn,hpath⟩

end Evidence

namespace Paths

theorem acquire (h : Paths mode s) (ht : x.rank = s.log.length)
    (hm : x.phase = s.count x.word) (hx : x.waits) :
    Paths mode (s.extend x (s.board.acquire x.word x.role)) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨x,last,hx,Evidence.start ht hm hx⟩
    obtain ⟨p,hp₀,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,hw,ev⟩ := h.truePath p hp₀
    exact ⟨q,old hq,hw,ev.learn ht hm hx⟩
  intro q hq hw hn
  rcases mem_extend.mp hq with hq | rfl
  · rcases h.pending _ hq hw hn with hg | ⟨p,hp,ev⟩
    · exact .inl (hg.mono old)
    exact .inr ⟨_, List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)), ev.learn ht hm hx⟩
  exact .inr ⟨_,List.mem_cons.mpr (.inl rfl),Evidence.start ht hm hw⟩

theorem post (h : Paths mode s) (ht : x.rank = s.log.length)
    (hm : x.phase = s.count x.word) (hx : 0 < x.width)
    (hb : b.paths = s.board.paths.map (·.carry x.word x.role)) :
    Paths mode (s.extend x b) := by
  constructor
  · intro p hp
    change p ∈ b.paths at hp
    rw [hb] at hp
    obtain ⟨p,hp₀,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,hw,ev⟩ := h.truePath p hp₀
    exact ⟨q,old hq,hw,ev.carry ht hm hx⟩
  intro q hq hw hn
  rcases mem_extend.mp hq with hq | rfl
  · rcases h.pending _ hq hw hn with hg | ⟨p,hp,ev⟩
    · exact .inl (hg.mono old)
    refine .inr ⟨p.carry x.word x.role,?_, ev.carry ht hm hx⟩
    change _ ∈ b.paths
    rw [hb]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨t,ht'⟩ := hw
  simp [Stamp.width,ht'] at hx

omit [DecidableEq A] in
theorem advance (h : Paths mode s) (seats : Seats mode s)
    (ok : (mode w).named || s.board.guarded w) : Paths mode (s.advance w) := by
  constructor
  · intro p hp
    obtain ⟨p,hp₀,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hp₁,hne⟩ := List.mem_filter.mp hp₀
    obtain ⟨q,hq,hw,ev⟩ := h.truePath p hp₁
    exact ⟨q,hq,hw,ev.publish seats (by simpa using hne)⟩
  intro q hq hw hn
  rcases h.pending _ hq hw hn with hg | ⟨p,hp,ev⟩
  · exact .inl hg
  by_cases he : p.word = w
  · have hnamed : (mode w).named = false := by rwa [← he, ev.word]
    have hg : s.board.guarded w := by simpa [hnamed] using ok
    have hc := List.all_eq_true.mp hg p hp
    exact .inl (ev.finish (by simpa [he] using hc))
  exact .inr ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa using he⟩,rfl⟩,
    ev.publish seats he⟩

end Paths

end Lachesis.Exec.Protocol.History

/-! ## Soundness of the executable phase fold -/

namespace Lachesis.Exec.Protocol

variable {W A : Type} [DecidableEq W] [DecidableEq A] {mode : W → Mode}

section

namespace History

variable {s : History W A} {w : W} {a : A} {t : Option Bool} {n : Nat} {u : Upd}

theorem Valid.wait (h : Valid mode s)
    (gate : s.board.mayWait (mode w) w a t)
    (x : Stamp W A) (eq : x = s.mark ⟨w,a,.wait t⟩) :
    Valid mode (s.extend x (s.board.acquire w a)) := by
  have hx : x.waits := ⟨t,by rw [eq]; rfl⟩
  have hz : x.width = 0 := by rw [eq]; rfl
  have hw : x.word = w := by rw [eq]; rfl
  have ha : x.role = a := by rw [eq]; rfl
  have ht : x.rank = s.log.length := by rw [eq]; rfl
  have hm : x.phase = s.count w := by rw [eq]; rfl
  have hp : x.phase = s.count x.word := by rw [hw,hm]
  have issue : Stamp.Issued mode s.log x := by
    refine ⟨?_,?_,?_,?_,by simp [hz]⟩
    · intro k hk
      have := hk.positive
      omega
    · intro r hr
      have et : t = r := Action.wait.inj (by rw [← hr,eq]; rfl)
      subst r
      rw [hw,hm,← h.align.parity]
      cases hn : (mode w).named <;> simp [Board.mayWait,hn] at gate ⊢
      · exact gate.1
      · exact gate.1
    · intro _ m k hlt hk
      obtain ⟨y,hy,hw',hphase,hk'⟩ := h.seats.filled x.word m k (.inl ⟨hlt.trans_eq hp,hk⟩)
      exact ⟨y,hy,hw',hphase,hk',ht ▸ (h.seats.past y hy).1⟩
    · intro _ hn j hj
      rw [hw] at hn
      obtain ⟨l,hl,prev⟩ := h.align.previous w j (hm.symm.trans hj)
      simp [Board.mayWait,hn,hl] at gate
      obtain ⟨q,hq,hqw,hword,hphase,hrole⟩ := prev _ gate.2
      exact ⟨q,hq,hword.trans hw.symm,hphase,hqw,hrole.trans ha.symm,ht ▸ (h.seats.past q hq).1⟩
  refine ⟨h.align.extend (fun _ => ⟨rfl,rfl,rfl⟩), h.seats.extend issue ht hp
    (by rw [eq]; rfl) (h.room _) ?_, ?_, ?_, h.room⟩
  · intro v
    simp [hz,used]
  · rw [← hw,← ha]
    exact h.paths.acquire ht hp hx
  · rw [← hw,← ha]
    refine h.links.acquire h.seats ht ?_ hp
    intro he
    have et : t = none := Action.wait.inj (by rw [← he,eq]; rfl)
    subst t
    rw [hw,ha]
    cases hn : (mode w).named <;> simp [Board.mayWait,hn] at gate
    exact gate

theorem Valid.send (h : Valid mode s)
    (gate : s.board.maySend mode w a n u)
    (x : Stamp W A) (eq : x = s.mark ⟨w,a,.send n u⟩) :
    let z := s.extend x (s.board.occupy w a n)
    z.Align ∧ Seats mode z ∧ Paths mode z ∧ z.Links ∧ z.used w ≤ (mode w).slots := by
  simp only [Board.maySend, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq] at gate
  obtain ⟨⟨⟨hn,hb⟩,hr⟩,hu⟩ := gate
  have hw : x.word = w := by rw [eq]; rfl
  have ha : x.role = a := by rw [eq]; rfl
  have ht : x.rank = s.log.length := by rw [eq]; rfl
  have hm : x.phase = s.count w := by rw [eq]; rfl
  have hs : x.start = (s.board.read w).used := by rw [eq]; rfl
  have hx : x.width = n := by rw [eq]; rfl
  have hp : x.phase = s.count x.word := by rw [hw,hm]
  have issue : Stamp.Issued mode s.log x := by
    refine ⟨?_,by simp [eq,mark],by simp [eq,mark,Stamp.waits],by simp [eq,mark,Stamp.waits],?_⟩
    · intro k hk
      rw [Stamp.covers,hs,hx] at hk
      rw [hw,hx]
      refine ⟨by omega,?_⟩
      have he := hu (k - (s.board.read w).used) (by omega)
      rw [Nat.add_sub_of_le hk.1] at he
      rw [he,eq]
      rfl
    · intro _ hm'
      have hnz : (s.board.read w).first = false :=
        Bool.eq_false_iff.mpr fun he => by have := (h.align.first w).mp he; omega
      simp only [Board.reused,hnz,Bool.false_or,List.any_eq_true,
        Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
      obtain ⟨p,hp',hw',hk⟩ := hr
      obtain ⟨q,hq,_,ev⟩ := h.paths.truePath p hp'
      have e : q.word = w := ev.word.symm.trans hw'
      exact ⟨q,hq,e.trans hw.symm,by rw [ev.current,e,hm],ev.known _ hk x ha (le_of_eq ht.symm)⟩
  refine ⟨h.align.extend ?_,h.seats.extend issue ht hp (by rw [hw]; exact hs) (h.room _) ?_,?_,?_,?_⟩
  · intro v
    by_cases hv : v = w <;> simp [Board.occupy,hv]
  · intro v
    by_cases hv : v = w <;> simp [Board.occupy,used,hw,hv,hx]
  · apply h.paths.post ht hp (by omega)
    rw [ha,hw]
    rfl
  · rw [← hw,← ha]
    exact h.links.post h.seats ht (by omega) hp n
  · simpa [used,extend,Board.occupy] using hb

end History

end

/-! ## A single symbolic check covers arbitrary paths of cuts -/

section

namespace History

variable {s : History W A} {b : Board W A}

theorem Valid.step (h : Valid mode s) {p : Packet W A}
    (hs : Board.step mode s.board p = some b) :
    ∃ r : History W A, r.board = b ∧ r.log = s.log ++ [s.mark p] ∧ Valid mode r := by
  obtain ⟨w,a,act⟩ := p
  cases act with
  | wait t =>
    simp only [Board.step] at hs
    split at hs
    · rename_i hg
      cases hs
      exact ⟨_,rfl,rfl,h.wait hg _ rfl⟩
    contradiction
  | send n u =>
    simp only [Board.step] at hs
    split at hs
    case isFalse => contradiction
    rename_i hg
    let x := s.mark ⟨w,a,.send n u⟩
    let z := s.extend x (s.board.occupy w a n)
    obtain ⟨al,seats,paths,links,hbound⟩ := h.send hg x rfl
    have bound : z.used w ≤ (mode w).slots := hbound
    have ne (v) (hne : v ≠ w) : z.used v < (mode v).slots := by
      simpa [z,used,extend,Board.occupy,hne] using h.room v
    have full : z.used w = (s.board.read w).used + n := by simp [z,used,extend,Board.occupy]
    split at hs
    · rename_i he
      split at hs
      · rename_i guard
        cases hs
        have hf := full.trans he
        refine ⟨z.advance w,rfl,rfl,al.advance paths w,seats.advance w hf,paths.advance seats guard,links.advance w,?_⟩
        intro v
        by_cases he' : v = w
        · subst v
          have hp : 0 < (mode w).slots := (Nat.zero_le _).trans_lt (h.room w)
          simpa [used,advance,Board.read_roll] using hp
        simpa [used,advance,Board.read_roll,he'] using ne v he'
      contradiction
    · rename_i hn
      cases hs
      refine ⟨z,rfl,rfl,al,seats,paths,links,?_⟩
      intro v
      by_cases he : v = w
      · subst v
        exact lt_of_le_of_ne bound (fun eq => hn (full.symm.trans eq))
      exact ne v he

theorem Valid.run (hv : Valid mode s) {l : List (Packet W A)}
    (h : Board.run mode s.board l = some b) :
    ∃ r : History W A, r.board = b ∧ r.log.map Stamp.toPacket = s.log.map Stamp.toPacket ++ l ∧
      Valid mode r := by
  induction l generalizing s with
  | nil =>
    have hb : s.board = b := Option.some.inj h
    exact ⟨s,hb,by simp,hv⟩
  | cons p l ih =>
    cases hx : Board.step mode s.board p with
    | none => simp [Board.run, List.foldlM_cons, hx] at h
    | some c =>
      obtain ⟨r,hr,hl,hok⟩ := hv.step hx
      have htail : Board.run mode r.board l = some b := by
        rw [hr]
        simpa [Board.run,List.foldlM_cons,hx] using h
      obtain ⟨z,hz,hm,hvalid⟩ := ih hok htail
      exact ⟨z,hz,by simp [hm,hl,mark],hvalid⟩

end History

theorem Board.certified (valid : ∀ w, (mode w).Valid) {l : List (Packet W A)} {b}
    (h : Board.run mode {} l = some b) :
    ∃ T, List.map Stamp.toPacket T = l ∧ Stamp.Checked mode T := by
  obtain ⟨s,_,he,hv⟩ := (History.valid_empty valid).run h
  exact ⟨s.log,he,hv.checked⟩

theorem Schedule.certified {Q : Type} [DecidableEq Q] (d : Schedule Q W A)
    (valid : ∀ w, (d.mode w).Valid) {fuel} (ok : d.accept fuel)
    {l} (path : d.Path d.start l) :
    ∃ T, List.map Stamp.toPacket T = l ∧ Stamp.Checked d.mode T := by
  obtain ⟨_,h⟩ := d.accepted_path ok path
  exact Board.certified valid h

end

end Lachesis.Exec.Protocol
