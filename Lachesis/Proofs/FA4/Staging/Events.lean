import Proofs.FA4.Staging.Classify

/-! # Reading staging events by name -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e j : E} {u k : Nat}

variable {n m : Nat} {r₀ : StepOut Loc}

theorem Source.full_bound (b : Batch ℓ) : b.full + 8 ≤ 240 := by
  have h := b.valid
  unfold Batch.full
  cases he : b.src <;> rw [he] at h <;> simp only [Source.valid, Source.full,Site.ring] at h ⊢ <;> omega

theorem Occurs.point {w : Bool} {op : Op} (h : Occurs ℓ t w p op) :
    p.outer-1 < passes ℓ t.1 ∧ p = op.point (p.outer-1) p.inner := by
  obtain ⟨ho,hi,_,hp⟩ := h
  cases p
  simp only [Op.point, Point.mk.injEq] at *
  exact ⟨by omega, by omega, trivial, hp⟩

theorem Records.touch_unit {name : E → Name (Thread ℓ) Loc}
    (hinj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {a₀ : Access Loc E .unit} {b₀ : Access Loc Nat .unit}
    (he : G.ev e = .unit j a₀) (hr : (runs t)[n]? = some r₀)
    (hb : (r₀.unit[u]?).bind (·[k]?) = some b₀) (hi : name j = .own t n 0 u)
    (ha : (⟨a₀.fp,a₀.op.mapR name⟩ : Access Loc _ .unit) = ⟨b₀.fp,b₀.op.mapR (.unit t n u)⟩)
    (hm : Records ℓ d t (f.wins t) (f.pos t n) r₀) :
    Touch d f G e ∨ Input d G e ∨ Shipped d f G e ∨
      ∃ off, off + 8 ≤ 240 ∧ ∃ v, G.ev e = .unit j (.signal (mbFp t.1 off) (.mb 0 (-16384)) v) := by
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨op,hocc,hrec⟩ := hm
  obtain ⟨ht,hp⟩ := hocc.point
  have hv := hocc.2.2.1
  cases op with
  | load s q =>
    obtain ⟨hw,hw',hs,hq⟩ := hv
    let b : Batch ℓ := ⟨(f.pos t n).outer-1,(f.pos t n).inner,s,hs⟩
    obtain ⟨src,dst,fill,v,w,rfl,hperm,hsrc⟩ := hrec
    cases u with
    | succ _ => simp at hb
    | zero =>
      have hqj := Prog.ev_own hn hi (x := .issue .bulkMb) (by rw [ownAt,hr]; rfl)
      have hat : At f G t (b.load q) 0 j := ⟨_,_,hlt,hp,hqj⟩
      have hop : G.asyncOp j = some .bulkMb := by simp [Exec.asyncOp,hqj]
      rcases k with _|_|_|k
      · obtain rfl : (⟨src,.read .weak (.feed .src) v⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
        rw [Access.mapR_read ha] at he
        exact .inr (.inl (input_read s.idx_mem he hsrc))
      · obtain rfl : (⟨dst,.copy 0⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
        obtain ⟨rd,rfl,hname⟩ := Access.mapR_copy ha
        obtain ⟨_,_,hrd,_,ha'⟩ := Prog.unit_ev hn hname hr
          (b0 := ⟨src,.read .weak (.feed .src) v⟩) rfl
        rw [Access.mapR_read ha'] at hrd
        exact .inl (.fill (fill_copy ht hw hw' hq hat hop he (input_read s.idx_mem hrd hsrc) hperm))
      · obtain rfl : (Access.signal (mbFp t.1 b.full) (.mb 0 (-16384)) w : Access Loc Nat .unit) = b₀ :=
          Option.some.inj hb
        rw [Access.mapR_signal ha] at he
        exact .inr (.inr (.inr ⟨b.full,Source.full_bound b,_,he⟩))
      · change ((if fill.isEmpty then [] else [⟨fill,.write .weak 0⟩] : List (Access Loc Nat .unit))[k]?) = some b₀ at hb
        split at hb
        · simp at hb
        · cases k with
          | succ _ => simp at hb
          | zero =>
            obtain rfl : (⟨fill,.write .weak 0⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
            rw [Access.mapR_write ha] at he
            exact .inl (.fill (fill_zero ht hw hw' hq hat hop he hperm))
  | store g q =>
    obtain ⟨hw,hw',hz,hg,hq⟩ := hv
    rw [hz] at hp
    obtain ⟨src,dst,v,rfl,hsrc,hdst⟩ := hrec
    cases u with
    | succ _ => simp at hb
    | zero =>
      have hqj := Prog.ev_own hn hi (x := .issue .bulkGroup) (by rw [ownAt,hr]; rfl)
      have hat : At f G t ((Op.store g q).point ((f.pos t n).outer-1) 0) 0 j := ⟨_,_,hlt,hp,hqj⟩
      have drain {r : E} (he : G.ev r = .unit j ⟨src,.read .weak (.feed .src) v⟩) :
          Drain f G t ((f.pos t n).outer-1) g q j r := by
        refine ⟨ht,hw,hw',hg,hq,⟨hat,⟨by simp [Exec.issueOf,he],by simp [Exec.asyncOp,hqj]⟩,.unit_read he⟩,
            ?_,_,_,he⟩
        intro l hl
        simp only [Exec.In, Exec.fp, he] at hl
        obtain ⟨m,hm,rfl⟩ := hsrc _ hl
        exact ⟨oBase g+16384*q+m,by omega,by omega,rfl⟩
      rcases k with _|_|k
      · obtain rfl : (⟨src,.read .weak (.feed .src) v⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
        rw [Access.mapR_read ha] at he
        exact .inl (.drain (drain he))
      · obtain rfl : (⟨dst,.copy 0⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
        obtain ⟨rd,rfl,hname⟩ := Access.mapR_copy ha
        obtain ⟨j',_,hrd,hi',ha'⟩ := Prog.unit_ev hn hname hr
          (b0 := ⟨src,.read .weak (.feed .src) v⟩) rfl
        rw [hinj (hi'.trans hi.symm),Access.mapR_read ha'] at hrd
        exact .inr (.inr (.inl ⟨t,_,g,q,_,_,_,drain hrd,he,
          by simpa only [Exec.In, Exec.fp, he] using hdst⟩))
      · simp at hb
  | vector =>
    rw [hrec.1] at hb
    simp at hb
  | proxy | commit | wait =>
    rw [show r₀ = _ from hrec] at hb
    simp at hb

theorem Records.touch_own {x : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,n) k (.acc x)) (hr : (runs t)[n]? = some r₀)
    (hb : (r₀.own[k]?).bind (·[m]?) = some (.acc x))
    (hm : Records ℓ d t (f.wins t) (f.pos t n) r₀) : Touch d f G e := by
  obtain ⟨op,hocc,hrec⟩ := hm
  obtain ⟨ht,hp⟩ := hocc.point
  have hv := hocc.2.2.1
  cases op with
  | vector g j =>
    obtain ⟨hw,hz,hg,hj⟩ := hv
    rw [hz] at hp
    obtain ⟨-,es,hown,hlen,hk⟩ := hrec
    rw [hown] at hb
    cases k with
    | succ _ => simp at hb
    | zero =>
      change es[m]? = some (.acc x) at hb
      have hm : m < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨v,hv⟩ := hk m hm
      rw [hb] at hv
      cases hv
      exact .write (t := t) (i := (f.pos t n).outer-1) (g := g) (j := j) (k := m)
        ⟨ht,hw,hg,hj,hm,⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,he⟩,_,v,he⟩
  | load =>
    obtain ⟨_,_,_,_,_,rfl,-⟩ := hrec
    cases k <;> cases m <;> simp at hb
  | store =>
    obtain ⟨_,_,_,rfl,-⟩ := hrec
    cases k <;> cases m <;> simp at hb
  | proxy | commit | wait =>
    rw [show r₀ = _ from hrec] at hb
    cases k <;> cases m <;> simp at hb

end Lachesis.FA4.Staging
