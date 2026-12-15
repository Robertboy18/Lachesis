import Proofs.Kit.Realizable.SingleWrites

/-!
# Write footprints and reserved locations of a valid step

Each thread event accesses ordinary data or a single resource word.
A meeting word must be for the current instance. The same facts cover
both a completed rendezvous and a failed one leaving just the offer.
-/

namespace Lachesis.Realizable

open Front Single

namespace ProperRecord

variable {slot : Loc} {x : Ev Loc} {r : StepOut Loc}

/-- A thread event is an ordinary action or names one resource word. -/
def Own (slot : Loc) (x : Ev Loc) : Prop :=
  Action x ∨ ∃ l, x.fp = [l] ∧ ∀ c q n, Loc.meet c q n = l → Loc.meet c q n = slot

theorem Own.proper {a : Access Loc Empty .thread} (h : Own slot (.acc a)) : Proper a := by
  rcases h with h | ⟨l,hf,_⟩
  · exact h.2
  · intro _
    change a.fp = [l] at hf
    rw [hf]
    exact List.nodup_singleton l

theorem Own.meet (h : Own slot x) (c q n) (hl : Loc.meet c q n ∈ x.fp) :
    Loc.meet c q n = slot := by
  rcases h with h | ⟨l,hf,hw⟩
  · obtain ⟨_,hd⟩ := h.data _ hl
    exact hd.not_meet.elim
  · rw [hf] at hl
    exact hw c q n (List.mem_singleton.mp hl)

theorem of_own {xs : List (List (Ev Loc))} (h : ∀ x ∈ xs.flatten, Own slot x) :
    Writes (Own slot) ⟨xs,[]⟩ := ⟨h,by simp⟩

theorem independent (h : Writes Action r) : Writes (Own slot) r :=
  ⟨fun x hx => .inl (h.actions x hx),h.work⟩

theorem point {l : Loc} (hf : x.fp = [l]) (hl : ∀ c q n, Loc.meet c q n = l → Loc.meet c q n = slot) :
    Own slot x := .inr ⟨l,hf,hl⟩

theorem access {a : Access Loc Empty .thread} {w : Win}
    (hd : ∀ l ∈ a.fp, Layout.Data w l)
    (hp : Proper a) : Own slot (.acc a) :=
  .inl ⟨⟨w,hd⟩,hp⟩

variable {env : Env Reg Loc} {s z : TState Reg} {i : Instr Reg} {a : Nat} {m : Meet}

theorem met {ord ys z' ok} (he : meetStep env s i a ord m ys z' ok = some (r,z))
    (hy : ∀ x ∈ ys.flatten, Own (env.meet s.meets) x) : Writes (Own (env.meet s.meets)) r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at he
  obtain ⟨_,_,_,_,_,_,he⟩ := he
  split at he
  · obtain ⟨rfl,_⟩ := Prod.mk.inj he
    apply of_own
    intro x hx
    rw [List.flatten_append] at hx
    rcases List.mem_append.mp hx with h|h
    · simp only [syncEvs,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> exact point rfl (fun _ _ _ e => e)
    · exact hy _ h
  · obtain ⟨rfl,_⟩ := Prod.mk.inj he
    apply of_own
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => e)

theorem tc {after rest} (he : tcStep env s i a m rest after = some (r,z))
    (hr : ∀ xs, rest () = some xs → ∀ x ∈ xs.flatten, Own (env.meet s.meets) x)
    (ha : ∀ x ∈ after.flatten, Own (env.meet s.meets) x) : Writes (Own (env.meet s.meets)) r := by
  simp only [tcStep] at he
  split at he
  · obtain ⟨xs,hx,he⟩ := Option.bind_eq_some_iff.mp he
    apply met he
    intro x h
    rw [List.flatten_append] at h
    exact (List.mem_append.mp h).elim (hr _ hx _) (ha _)
  · simp only [Option.bind_eq_bind,Option.bind_some,List.nil_append] at he
    exact met he ha

theorem issued {iss bs s'} (he : tcIssue env s i a m iss bs s' = some (r,z))
    (hw : Work bs) : Writes (Own (env.meet s.meets)) r := by
  unfold tcIssue at he
  obtain ⟨⟨r',z'⟩,hm,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  have h := met hm (by simp)
  refine ⟨?_,by simpa using hw⟩
  intro x hx
  simp only [List.flatten_cons,List.cons_append,List.nil_append,List.mem_cons] at hx
  rcases hx with rfl|h'
  · exact .inl trivial
  · exact h.actions _ h'

end ProperRecord

/-! ## Every valid step gives a proper record

A disabled line is silent. Independent lines use the same write and
width argument as single-thread replay. What remains are retrying
reads and rendezvous, including the allocator and warp unit work. -/

namespace ProperRecord

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat}
    {s z : TState Reg} {r : StepOut Loc} {slot : Loc}

private theorem cells (geo : Layout.Facts ℓ d) {k n a cs} {op : Op Empty .thread}
    (hn : nUnits n = some k) (hc : (ℓ.env d c t).span a 128 (32 * k) = some cs) :
    Own slot (.acc ⟨cs,op⟩) := by
  obtain ⟨_,bd⟩ := Layout.units_bound hn
  exact .inl (fixed (geo.span hc (by decide) bd))

private theorem matrix (geo : Layout.Facts ℓ d) {tr n i ls} {α : Type} {ys : List α}
    {f : List Loc × α → Op Empty .thread}
    (hl : (ℓ.env d c t).matrixCells tr n i = some ls) :
    ∀ x ∈ (ls.zip ys).map (fun p => Ev.acc ⟨p.1,f p⟩), Own slot x := by
  intro x hx
  obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
  exact .inl (fixed ((geo.matrixCells hl).2 l (List.of_mem_zip hz).1))

private theorem words {sh n a h ls} {α : Type} {ys : List α}
    {f : Loc × α → Op Nat .unit} (hl : (ℓ.env d c t).tcCells sh n a h = some ls) :
    Single.Work ((ls.zip ys).map (fun p => ⟨[p.1],f p⟩)) := by
  intro b hb
  obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hb
  refine ⟨⟨.sp .tmem,?_⟩,fun _ => List.nodup_singleton _⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact (Layout.tcCells hl).2 _ (List.of_mem_zip hz).1

set_option maxHeartbeats 1600000 in
private theorem dependent (geo : Layout.Facts ℓ d) {i : Instr Reg} {choice : Choice i}
    (hi : ¬ Realizable.independent i) (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) :
    Writes (Own ((ℓ.env d c t).meet s.meets)) r := by
  cases i <;> try exact (hi rfl).elim
  all_goals try (change _ × _ at choice; obtain ⟨_,_⟩ := choice)
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case waitLoop | spin =>
    obtain ⟨_,_,_,he,rest⟩ := h
    cases_type* And Exists
    subst_vars
    apply of_own
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact access (geo.bytes he).2.2 (fun hw => by cases hw)
  case casSpin =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,_,_,rfl,_⟩ := h
    apply of_own
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact .inl (fixed (geo.bytes he))
  case bar =>
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    apply met h
    intro x hx
    simp only [barEvs] at hx
    split at hx <;> simp at hx
    · rcases hx with rfl|rfl <;> exact point rfl (fun _ _ _ e => by cases e)
    · subst x; exact point rfl (fun _ _ _ e => by cases e)
  case cluWait | cluArrive =>
    obtain ⟨_,_,h⟩ := h
    apply met h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)
  case barWarp | shfl | vote | redux | elect | mmaSync =>
    try cases_type* And Exists
    apply met (by assumption)
    simp
  case tcWait =>
    apply met h
    intro x hx
    simp at hx
    subst x
    exact .inl trivial
  case setmaxnreg =>
    obtain ⟨l,hl,h⟩ := h
    have he : l = .wg c (t/128) := (Option.some.inj hl).symm
    subst l
    apply met h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)
  case alloc =>
    obtain ⟨_,_,k,hk,l,hl,_,_,ld,hd,ss,hss,h⟩ := h
    obtain rfl := Option.some.inj ((ℓ.sides d geo.paired c t).symm.trans hss)
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    apply tc h
    · intro xs h
      simp [ℓ.pair_none d geo.paired,Side.own,Option.bind_eq_some_iff] at h
      obtain ⟨_,cs,hc,rfl⟩ := h
      intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact point rfl (fun _ _ _ e => by cases e)
      · exact cells geo hk hc
      · exact .inl (fixed (geo.bytes hd))
      · exact point rfl (fun _ _ _ e => e)
    · intro x hx
      simp at hx
      subst x
      exact point rfl (fun _ _ _ e => e)
  case dealloc =>
    obtain ⟨_,_,_,_,k,hk,l,hl,h⟩ := h
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    have hp : (ℓ.env d c t).pair = none := ℓ.pair_none d geo.paired c t
    apply tc h _ (by simp [Env.peerWait_unpaired hp])
    intro xs h
    obtain ⟨_,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact point rfl (fun _ _ _ e => by cases e)
    · exact cells geo hk hc
  case relinquish =>
    obtain ⟨l,hl,h⟩ := h
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    have hp : (ℓ.env d c t).pair = none := ℓ.pair_none d geo.paired c t
    apply tc h _ (by simp [Env.peerWait_unpaired hp])
    intro xs h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)
  case tcLd | tcSt =>
    obtain ⟨_,_,_,hl,_,_,h⟩ := h
    apply issued h
    exact words hl
  case ldmatrix | stmatrix =>
    cases_type* And Exists
    rename_i h
    split at h
    · rename_i hls
      apply met h
      rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact matrix geo hls
    · apply met h; simp

end ProperRecord

theorem proper_record {ℓ : KLaunch} {d : KDecoded} (geo : Layout.Facts ℓ d)
    {c t : Nat} {s z : TState Reg} {r : StepOut Loc}
    (hv : Valid (ℓ.env d c t) s r z) : Writes (ProperRecord.Own ((ℓ.env d c t).meet s.meets)) r := by
  unfold Valid at hv
  split at hv
  · rename_i g i _
    obtain ⟨choice,h⟩ := hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h
    · by_cases hi : independent i
      · exact ProperRecord.independent (Single.writes geo hi h)
      · exact ProperRecord.dependent geo hi h
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
      exact ProperRecord.independent Single.silent
  · exact hv.elim

end Lachesis.Realizable
