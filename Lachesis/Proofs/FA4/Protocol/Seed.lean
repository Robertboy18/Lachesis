import Proofs.FA4.Protocol.Locate

/-! # The initial write on each active word -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b i : Nat} {a q z : E} {c : Fin ℓ.nctas} {w : Word} {keep : Word → Prop}

theorem arr_touch (ha : (plan f G keep).Arr (c,w) a) : Touch f G c w a := by
  obtain ⟨_,_,_,_,_,_,hc,hl,hs,ha⟩ := ha
  exact .update hc hl hs ha

theorem wait_touch (ha : (plan f G keep).Wait (c,w) a) : Touch f G c w a := by
  obtain ⟨_,_,_,_,_,hc,hl,hs,ha⟩ := ha
  exact .wait hc hl hs ha

theorem active_touch (ha : (plan f G keep).Active (c,w)) : keep w ∧ ∃ a, Touch f G c w a := by
  rcases ha with ⟨a,ha|ha⟩
  · exact ⟨ha.choose_spec.choose_spec.1,a,arr_touch ha⟩
  · exact ⟨ha.choose_spec.1,a,wait_touch ha⟩

theorem Context.word (h : Context d f G) (hw : w.Valid) (hk : keep w)
    (hfp : G.fp z = w.fp c.val) (hz : G.Writes z) (hn : ¬G.Reads z)
    (hv : G.wv z = w.mode.state 0 ∅)
    (hi : ∀ x, G.IsInit x → G.Overlap x z → ¬G.IsInit z ∨ x = z)
    (hu : ∀ x b, w = .mb b → Fresh f G c b x → x = z)
    (ho : ∀ x, Touch f G c w x → G.IsInit z ∨ G.Cause z x) :
    (plan f G keep).Word G (c,w) z := by
  obtain ⟨l,hl⟩ := Word.byte hw c.val
  have hb : G.In z l := by rw [Exec.In,hfp]; exact hl
  have read : ∀ x, G.Reads x → G.SameFp x z → ¬G.IsInit x → Touch f G c w x := by
    intro x hr hf hx
    rcases h.at_byte hw hl hx ((hf l).mpr hb) with ht | ⟨_,_,hf⟩
    · exact ht
    exact (hf.no_read h hr).elim
  have same : ∀ x, Touch f G c w x → G.SameFp x z := by
    intro x ht l
    simp [Exec.In,(ht.onWord h).fp,hfp]
  refine ⟨⟨l,hb⟩,hz,hn,hv,?_,fun x hr hf hx => ho x (read x hr hf hx),
    fun x hx => same x (arr_touch hx),fun x hx => same x (wait_touch hx),
    fun a ha x hr hf hx => ((arr_touch ha).onWord h).moral ((read x hr hf hx).onWord h)⟩
  intro x hx hov
  by_cases hinit : G.IsInit x
  · rcases hi x hinit hov with h | h
    · exact .inl ⟨hinit,h⟩
    exact .inr (.inl h)
  obtain ⟨l',hl',hzl⟩ := hov
  rw [Exec.In,hfp] at hzl
  rcases h.at_byte hw hzl hinit hl' with ht | ⟨b,he,hf⟩
  · exact .inr (.inr ((ht.info h).2.2.2 hx hk))
  exact .inr (.inl (hu x b he hf))

theorem Context.bar_word (h : Context d f G) (c : Fin ℓ.nctas) (hi : i < 16) (hk : keep (.bar i)) :
    ∃ z, (plan f G keep).Word G (c,.bar i) z := by
  obtain ⟨z,he⟩ := h.cut.initial (.bar c.val ⟨i,hi⟩)
  refine ⟨z,h.word hi hk (by simp [Exec.fp,he,Word.fp,hi])
    (by simp [Exec.Writes,he]) (by simp [Exec.Reads,Exec.acc?,he]) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ => .inl ⟨_,_,he⟩)⟩
  · rw [Word.bar_init]
    simp only [Exec.wv,he]
    rfl
  · rintro x ⟨l,v,hx⟩ ⟨l',hl,hl'⟩
    simp [Exec.In,Exec.fp,hx,he] at hl hl'
    subst l' l
    exact .inr (h.cut.events.init_unique hx he)

theorem Fresh.word (hz : Fresh f G c b z) (h : Context d f G) (hk : keep (.mb b))
    (hu : ∀ x, Fresh f G c b x → x = z)
    (ho : ∀ x, Touch f G c (.mb b) x → G.Cause z x) :
    (plan f G keep).Word G (c,.mb b) z := by
  obtain ⟨_,_,_,hv,he⟩ := hz.event h
  refine h.word hz.valid hk (hz.fp h) (by simp [Exec.Writes,he,Exec.acc?,Op.writes]) (hz.no_read h)
    ?_ (fun _ _ _ => .inl (Exec.not_init_own he)) ?_ (fun x hx => .inr (ho x hx))
  · rw [Word.init]
    simp [Exec.wv,he,Exec.acc?,hv]
  · rintro x _ he hx
    cases he
    exact hu _ hx

end Lachesis.FA4.Protocol
