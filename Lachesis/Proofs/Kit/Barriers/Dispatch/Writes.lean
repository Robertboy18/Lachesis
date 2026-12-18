import Proofs.Kit.Barriers.Dispatch.Ledger
import Proofs.Kit.Barriers.Trace.Placement
import Proofs.Kit.Protocol.Contributions
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Cut

/-!
# The writers of a mailbox in the issued execution

An arbitrary event is identified by its position in an issued record.
Only a cancellation writes the reply area. Its completion and the two
kinds of arrivals account for all updates of the counter words, even
when the sending lane has gone past a failure.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Ledger

open Front Prog Exec.Protocol

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  (L : Ledger m ℓ v base issued) {w : E} {b : Loc}

include L

private theorem aligned_at (f : Bool) :
    ((if f then m.full else m.empty)-base)%8 = 0 := by
  cases f
  · exact L.aligned.2
  exact L.aligned.1

private theorem word_byte {c : Nat} {f : Bool}
    (mem : b ∈ LocalWord.fp v c (.mb ((if f then m.full else m.empty)-base))) :
    ∃ n, b = .byte v (some (c,none)) n ∧
      (m.band.first ≤ base+n ∧ base+n < m.band.stop) ∧ base+n < m.box := by
  rw [LocalWord.fp,ite_eq_left (L.aligned_at f)] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at hi
  have low := L.low
  have sep := L.separate
  refine ⟨_,rfl,?_⟩
  cases f <;> simp only [Monitor.band,Bool.false_eq_true,ite_true,ite_false] at low ⊢ <;> omega

private theorem box_byte {c : Nat} (mem : b ∈ span v c (m.box-base) 16) :
    ∃ n, b = .byte v (some (c,none)) n ∧
      (m.band.first ≤ base+n ∧ base+n < m.band.stop) ∧ m.box ≤ base+n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at hi
  have low := L.low
  refine ⟨_,rfl,?_⟩
  simp only [Monitor.band] at low ⊢
  omega

variable (j : Fin ℓ.nctas) (he : (ℓ.prog d).Executes issued G)
  (inj : Function.Injective name)
  (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))

include he hn

set_option maxHeartbeats 600000 in
private theorem classified {P : Prop} {home byte : Nat}
    (wr : G.Writes w) (ni : ¬G.IsInit w) (hit : G.In w (.byte v (some (home,none)) byte))
    (inside : m.band.first ≤ base+byte ∧ base+byte < m.band.stop)
    (box : ∀ t i, i < (issued t).length → L.act t i = .send → name w = .unit t i 0 0 →
      G.fp w = span v t.1 (m.box-base) 16 → P)
    (word : ∀ (c : Fin ℓ.nctas) (f : Bool),
      G.fp w = LocalWord.fp v c (.mb ((if f then m.full else m.empty)-base)) →
      (G.IsMbarInit w ∧ G.wv w = .mbar (.fresh (if f then 1 else ℓ.nthreads)) ∧
        (∃ l i, i < (issued (c,l)).length ∧ L.act (c,l) i = .init f ∧ name w = .own (c,l) i 0 0) ∨
       G.ctaOf w = c.val ∧
        if f then Update G w (.mb 1 16) ∨ Update G w (.mb 0 (-16)) ∧ ∃ n, L.send name c n w
        else Update G w (.mb 1 0) ∧ ∃ l n, L.ack name c l n w) → P) : P := by
  cases ev : G.ev w with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t pos k x =>
    obtain ⟨i,a,rfl,label,atI⟩ := own_name hn ev
    obtain ⟨r,hr,slot⟩ := Option.bind_eq_some_iff.mp atI
    have hi := (List.getElem?_eq_some_iff.mp hr).1
    have recd := L.record hr
    have cta : G.ctaOf w = t.1.val := he.own_cta ev
    cases x with
    | acc ac =>
      have writes : ac.op.writes := by simpa [Exec.Writes,Exec.acc?,ev,Warp.writes_mapR] using wr
      cases act : L.act t i <;> rw [act] at recd
      case quiet =>
        obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp slot
        have miss := (recd home byte inside).1 st (List.mem_of_getElem? hs) ac
          (List.mem_of_getElem? ha) writes
        exact (miss (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit)).elim
      case init f =>
        obtain ⟨c,hc,rfl⟩ := recd
        cases k <;> cases a <;> simp at slot
        subst ac
        rw [L.width] at hc
        refine word t.1 f (by rw [Exec.fp,ev]; rfl)
          (.inl ⟨⟨_,_,_,_,_,ev⟩,?_,t.2,i,hi,act,label⟩)
        exact (LemSync.mb_init ev).2.2.trans (by rw [hc])
      case expect =>
        obtain ⟨y,rfl⟩ := recd
        cases k <;> cases a <;> simp at slot
        subst ac
        exact word t.1 true (by rw [Exec.fp,ev]; rfl)
          (.inr ⟨cta,.inl ⟨.thread,.cta,some .ret,y,by rw [Exec.acc?,ev]; rfl,trivial⟩⟩)
      case send =>
        obtain ⟨_,_,rfl⟩ := recd
        cases k <;> cases a <;> simp at slot
      case wait =>
        obtain ⟨_,_,rfl⟩ := recd
        rcases k with _|_|k <;> cases a <;> simp at slot
        all_goals subst ac; contradiction
      case ack =>
        obtain ⟨y,rfl⟩ := recd
        cases k <;> cases a <;> simp at slot
        subst ac
        have pos := (L.turns t).ack_pos hi act
        exact word t.1 false (by rw [Exec.fp,ev]; rfl)
          (.inr ⟨cta,⟨.thread,.cta,some .ret,y,by rw [Exec.acc?,ev]; rfl,trivial⟩,
            t.2,_,i,hi,act,(Nat.sub_add_cancel pos).symm,label⟩)
    | _ => simp [Exec.Writes,Exec.acc?,ev] at wr
  | unit src ac =>
    obtain ⟨t,i,u,a,r,x,label,hr,slot,issuer,eq⟩ := unit_name hn ev
    have hi := (List.getElem?_eq_some_iff.mp hr).1
    have recd := L.record hr
    obtain ⟨fp,op⟩ := Access.mk.inj eq
    cases act : L.act t i <;> rw [act] at recd
    case quiet =>
      obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp slot
      have same := congrArg Op.writes op
      rw [Warp.writes_mapR,Warp.writes_mapR] at same
      have writes : x.op.writes := by simpa [Exec.Writes,Exec.acc?,ev,same] using wr
      have miss := (recd home byte inside).2 st (List.mem_of_getElem? hs) x
        (List.mem_of_getElem? ha) writes
      exact (miss (by simpa [Exec.In,Exec.fp,ev,fp] using hit)).elim
    case init => obtain ⟨_,_,rfl⟩ := recd; simp at slot
    case expect => obtain ⟨_,rfl⟩ := recd; simp at slot
    case wait => obtain ⟨_,_,rfl⟩ := recd; simp at slot
    case ack => obtain ⟨_,rfl⟩ := recd; simp at slot
    case send =>
      obtain ⟨response,y,rfl⟩ := recd
      cases u <;> rcases a with _|_|a <;> simp at slot
      · subst x
        exact box t i hi act label (by rw [Exec.fp,ev]; exact fp)
      subst x
      have loc : G.fp w = LocalWord.fp v t.1 (.mb (m.full-base)) := by rw [Exec.fp,ev]; exact fp
      have upd : Update G w (.mb 0 (-16)) := by
        obtain ⟨_,o⟩ := ac
        refine ⟨.unit,.cluster,none,y,?_,trivial⟩
        cases o <;> simp [Access.signal,Op.mapR] at op
        simp [Exec.acc?,ev,op]
      have issue : G.ev src = .own t (t,i) 0 (.issue (.tryCancel response)) :=
        ev_own hn issuer (by simp [ownAt,hr])
      have source : Chart.Source G t i w := ⟨_,_,_,issue,.inr (by rw [Exec.issueOf,ev])⟩
      have cta := (source.here he.upTo loc (upd.modifies rfl).obj).1
      exact word t.1 true loc (.inr ⟨cta,.inr ⟨upd,_,t.2,i,hi,act,rfl,label⟩⟩)

theorem writer (wr : G.Writes w) (ni : ¬G.IsInit w) (hit : G.In w b)
    (mem : b ∈ span v j (m.box-base) 16) :
    ∃ l i, i < (issued (j,l)).length ∧ L.act (j,l) i = .send ∧ name w = .unit (j,l) i 0 0 := by
  obtain ⟨n,rfl,inside,above⟩ := L.box_byte mem
  apply L.classified he hn wr ni hit inside
  · intro t i hi act label fp
    rw [Exec.In,fp] at hit
    obtain ⟨_,eq,_⟩ := L.box_byte hit
    have same : j = t.1 := Fin.ext (Prod.mk.inj (Option.some.inj (Loc.byte.inj eq).2.1)).1
    subst j
    exact ⟨_,_,hi,act,label⟩
  intro c f fp _
  rw [Exec.In,fp] at hit
  obtain ⟨_,eq,_,below⟩ := L.word_byte hit
  rw [(Loc.byte.inj eq).2.2] at above
  exact (not_le_of_gt below above).elim

private theorem changed (f : Bool) {s : MbState}
    (wr : G.Writes w) (hit : G.In w b)
    (mem : b ∈ LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base)))
    (val : G.wv w = .mbar s) :
    G.fp w = LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base)) ∧
    (G.IsMbarInit w ∧ s = .fresh (if f then 1 else ℓ.nthreads) ∧
      (∃ l i, i < (issued (j,l)).length ∧ L.act (j,l) i = .init f ∧ name w = .own (j,l) i 0 0) ∨
     G.ctaOf w = j.val ∧
      if f then Update G w (.mb 1 16) ∨ Update G w (.mb 0 (-16)) ∧ ∃ n, L.send name j n w
      else Update G w (.mb 1 0) ∧ ∃ l n, L.ack name j l n w) := by
  obtain ⟨n,rfl,inside,below⟩ := L.word_byte mem
  have ni : ¬G.IsInit w := by
    rintro ⟨l,y,ev⟩
    have eq : Loc.byte v (some (j,none)) n = l := by simpa [Exec.In,Exec.fp,ev] using hit
    subst l
    rw [Exec.wv,ev,he.initial_value ev] at val
    contradiction
  apply L.classified he hn wr ni hit inside
  · intro t i _ _ _ fp
    rw [Exec.In,fp] at hit
    obtain ⟨_,eq,_,above⟩ := L.box_byte hit
    rw [(Loc.byte.inj eq).2.2] at below
    exact (not_le_of_gt below above).elim
  intro c g fp kind
  rw [Exec.In,fp] at hit
  obtain ⟨home,same⟩ := LocalWord.apart hit mem
  obtain rfl := Fin.ext (a := c) (b := j) home
  have flag : g = f := by
    have offset := LocalWord.mb.inj same
    have hf : base ≤ m.full := L.low.trans (min_le_left ..)
    have he : base ≤ m.empty := L.low.trans ((min_le_right ..).trans (min_le_left ..))
    have diff : m.full-base ≠ m.empty-base := by
      intro eq
      exact L.separate.1 ((Nat.sub_add_cancel hf).symm.trans
        ((congrArg (· + base) eq).trans (Nat.sub_add_cancel he)))
    cases g <;> cases f <;> first | rfl | exact (diff offset).elim | exact (diff offset.symm).elim
  subst g
  refine ⟨fp,?_⟩
  rcases kind with ⟨init,fresh,start⟩ | update
  · exact .inl ⟨init,Val.mbar.inj (val.symm.trans fresh),start⟩
  exact .inr update

private theorem start (f : Bool) (init : G.IsMbarInit w)
    (fp : G.fp w = LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base))) :
    ∃ l i, i < (issued (j,l)).length ∧ L.act (j,l) i = .init f ∧ name w = .own (j,l) i 0 0 := by
  obtain ⟨_,_,_,_,_,ev⟩ := init
  obtain ⟨wr,nrd,val⟩ := LemSync.mb_init ev
  have mem : Loc.byte v (some (j,none)) ((if f then m.full else m.empty)-base) ∈
      LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base)) := by
    rw [LocalWord.fp,ite_eq_left (L.aligned_at f)]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
  rcases (L.changed j he hn f wr (by rwa [Exec.In,fp]) mem val).2 with ⟨_,_,pos⟩ | ⟨_,upd⟩
  · exact pos
  exfalso
  apply nrd
  split at upd
  · rcases upd with h | ⟨h,_⟩ <;> exact (h.modifies rfl).reads
  exact (upd.1.modifies rfl).reads

include inj

private theorem first_unique (f : Bool) {z w : E} (iz : G.IsMbarInit z)
    (fz : G.fp z = LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base)))
    (iw : G.IsMbarInit w)
    (fw : G.fp w = LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base))) : z = w := by
  have winner {l : Fin ℓ.nthreads} {i} (hi : i < (issued (j,l)).length)
      (act : L.act (j,l) i = .init f) : l.val/32 = m.seed ∧ L.won (j,l) := by
    have pass := ((L.turns (j,l)).step i hi).1
    simp only [act,Monitor.permits,Bool.and_eq_true,beq_iff_eq] at pass
    exact pass.1.1.1
  obtain ⟨l,i,hi,ai,ni⟩ := L.start j he hn f iz fz
  obtain ⟨l',i',hi',ai',ni'⟩ := L.start j he hn f iw fw
  obtain ⟨seed,win⟩ := winner hi ai
  obtain ⟨seed',win'⟩ := winner hi' ai'
  have same : l = l' := congrArg Prod.snd
    (L.one (t := (j,l)) (u := (j,l')) rfl (seed.trans seed'.symm) win win')
  subst l'
  have eq := (L.turns (j,l)).init_unique hi hi' ai ai'
  subst i'
  exact inj (ni.trans ni'.symm)

theorem counters (pos : 0 < ℓ.nthreads) :
    (∃ inv, Counter G (LocalWord.fp v j (.mb (m.full-base))) j.val 1 (fun e => ∃ i, L.send name j i e) inv) ∧
    (∃ inv, Counter G (LocalWord.fp v j (.mb (m.empty-base))) j.val ℓ.nthreads
      (fun e => ∃ l i, L.ack name j l i e) inv) := by
  constructor
  · apply Counter.completions (bytes := 16) he.upTo.finite_noninitial
      (L.first_unique j he inj hn true) (by decide)
    intro a l s wr hit mem val
    obtain ⟨fp,kind⟩ := L.changed j he hn true wr hit mem val
    exact ⟨fp,kind.imp_left (fun h => ⟨h.1,h.2.1⟩)⟩
  apply Counter.arrivals he.upTo.finite_noninitial (L.first_unique j he inj hn false) pos
  intro a l s wr hit mem val
  obtain ⟨fp,kind⟩ := L.changed j he hn false wr hit mem val
  exact ⟨fp,kind.imp_left (fun h => ⟨h.1,h.2.1⟩)⟩

#print axioms writer
#print axioms counters

end Lachesis.Flow.Barriers.Mailbox.Ledger
