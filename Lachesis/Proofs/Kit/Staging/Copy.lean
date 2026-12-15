import Proofs.Kit.Matrix.Unit

/-! # Naming a copy's source event through its record -/

namespace Lachesis

variable {E B L : Type} {a : Access L E .unit} {g : E → B} {fp : List L}

theorem Access.mapR_copy {x : B}
    (h : (⟨a.fp,a.op.mapR g⟩ : Access L B .unit) = ⟨fp,.copy x⟩) :
    ∃ r, a = ⟨fp,.copy r⟩ ∧ g r = x := by
  obtain ⟨p,u⟩ := a
  cases u <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨_,rfl,rfl⟩

theorem Access.mapR_signal {u : Upd} {v : Val}
    (h : (⟨a.fp,a.op.mapR g⟩ : Access L B .unit) = .signal fp u v) :
    a = .signal fp u v := by
  obtain ⟨p,u⟩ := a
  cases u <;> simp [Op.mapR,Access.signal] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

variable {Th Cta Clu R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {t : Th} {n j u k : Nat} {r : StepOut L} {x : Ev L}

theorem Prog.Executes.unit_copy (h : P.Executes runs G) {dst src : List L} {s : Strength Rd} {o v}
    (hr : (runs t)[n]? = some r) (hb : (r.unit[u]?).bind (·[j]?) = some ⟨dst,.copy k⟩)
    (hs : (r.unit[u]?).bind (·[k]?) = some ⟨src,.read s o v⟩) (hi : ownAt runs t n 0 u = some x) :
    ∃ e q rd, G.ev e = .unit q ⟨dst,.copy rd⟩ ∧ G.ev q = .own t (t,n) 0 x ∧
      G.ev rd = .unit q ⟨src,.read s o v⟩ := by
  obtain ⟨name,hinj,hcov,hn,-⟩ := h
  obtain ⟨e,he⟩ := hcov (.unit t n u j) (by
    simp only [Prog.evAt,hr,Option.bind_some]
    cases hu : r.unit[u]? with
    | none => simp [hu] at hb
    | some us => simp only [hu,Option.bind_some] at hb ⊢; simp [hb])
  obtain ⟨q,a,hq,hj,ha⟩ := Prog.unit_ev hn he hr hb
  obtain ⟨rd,rfl,hrd⟩ := Access.mapR_copy ha
  obtain ⟨q',a',he',hj',ha'⟩ := Prog.unit_ev hn hrd hr hs
  obtain rfl := hinj (hj'.trans hj.symm)
  rw [Access.mapR_read ha'] at he'
  exact ⟨_,_,_,hq,Prog.ev_own hn hj hi,he'⟩

end Lachesis
