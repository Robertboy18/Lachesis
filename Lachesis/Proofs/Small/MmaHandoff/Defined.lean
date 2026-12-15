import Proofs.Small.MmaHandoff.Progress
import Proofs.Small.MmaHandoff.Output

/-!
# The Blackwell multiply's hand-off: no thread is stuck

`defined`: no admitted execution of runs of the launch's threads, stopped anywhere, leaves a thread where no step is
valid (`¬Prog.Undefined`), for every launch of one CTA of 64 threads the contract admits whose output allocation is
4-aligned with room for 32 words (where the output store cannot reach the allocation,
a lane has no step there). The contract admits every fill word below `2^32` and output allocation below the shared
window (`admits`).
A thread has a step wherever it is not faulted and its loads of `taddr` and of the output pointer decide no step away
(`progress`, `Steps`). In an admitted execution of runs stopped anywhere:

- **The address** (`grant_unit`, `load_steps`): every load of `taddr` returns lane 0's store of the granted address
  (`taddr_val`), whose 128 lanes of 32 columns are cells (`span_lt`), so it gives its register a unit's address below
  512; where lane 0's run has not passed its allocation, no thread's has passed its first `bar.sync 0` (`arr_at`), so
  none loaded. The output pointer's load returns the argument (`out_num`, `inits_p8`).
- **The meetings** (`meet_offer`, `no_fault`): every meeting is its warp's meeting `m`, offering `offers`' `m`th, the
  `tcgen05.ld`'s the address its lane loaded (`run_offer`), the granted one. So under `Prog.Met` every instance holds
  that offer alone and passes its checks, and since a fault comes only from a failed meeting (`fault_last`), no thread
  is faulted.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- A function giving some value on a list gives one on each of its elements. -/
theorem isSome_of_mapM {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {x : α} (hx : x ∈ xs) : (f x).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hlen, hget⟩ := mapM_getElem? h
  have h2 := hget i
  rw [List.getElem?_eq_getElem hi] at h2
  rw [show f xs[i] = ys[i]? from h2]
  simp [hlen, hi]

/-- **A launch thread's 128 lanes of 32 columns from address `a` are cells only below column 512 of lane 0**: lane 0's
and lane 127's first cells are, so `a` names lane 0 (`tmemAt`, `Vars.locateIn`). -/
theorem span_lt {d : KDecoded} {fill : Nat} {out : Alloc} {c t a : Nat} {cs : List Loc}
    (h : ((launch fill out).env d c t).span a 128 32 = some cs) : a % 2 ^ 32 < 512 := by
  have hm : ∀ r < 128, (((launch fill out).env d c t).locate (.sp .tmem) 1 (tmemAt a r 0)).isSome := fun r hr =>
    isSome_of_mapM h (by simp only [List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨r, hr, 0, by norm_num, rfl⟩)
  have h0 := hm 0 (by norm_num)
  have h1 := hm 127 (by norm_num)
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn, tmemAt, tmemLane, tmemCol, tmemCols, tmemLanes, Nat.reducePow,
    Nat.reduceMul, Nat.add_zero, Nat.mul_zero] at h0 h1
  norm_num
  split_ifs at h0 h1 with c0 c1 <;> simp at h0 h1
  omega

/-- **A warp-0 lane's `tcgen05.ld` meeting** (record `17 + o0 t`, held or failed) offers line 18 and the address its load
of `taddr` (record `bp 0 t + 1`) gave its register, modulo `2^32`. -/
theorem run_offer {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {kk j : Nat} {l : Loc} {o : Offer} {y : Offers}
    (hm : (17 + o0 t, kk, j, Ev.meet l o y) ∈ positions rs) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      o = ⟨18, a % 2 ^ 32⟩ := by
  have hl := (positions_prefix (List.prefix_refl _) hm).2
  -- the run passes the address's load, then its `tcgen05.ld` record, held or failed
  obtain ⟨a, rs1, v, w, r, hB, hp, hr⟩ : ∃ a rs1 v w r, B15 env t a rs1 ∧ rs1 ++ [e, wt v w, fn .tcAfter, r] <+: rs ∧
      ((∃ i u0 w0 ls x m, r = tld env (a % 2 ^ 32) i u0 w0 ls x m) ∨
        ∃ i ls x m, r = tldBad env (a % 2 ^ 32) i ls x m) := by
    rcases (upto0 hA ht).l19 (by omega) with ⟨a, m, rs0, ⟨rs1, v, w, i, u0, w0, ls, x, hB, -, -, rfl⟩, hp⟩ |
      ⟨a, rs1, v, w, i, ls, x, m, hB, rfl⟩
    · exact ⟨a, rs1, v, w, _, hB, by simpa using hp, .inl ⟨i, u0, w0, ls, x, m, rfl⟩⟩
    · exact ⟨a, rs1, v, w, _, hB, List.prefix_refl _, .inr ⟨i, ls, x, m, rfl⟩⟩
  obtain ⟨rs2, i1, u1, w1, u1', w1', va, hF, hva, rfl⟩ := hB
  have h13 := hF.shaped.2
  simp only [ht, ↓reduceIte] at h13
  have hp' : rs2 ++ ([barRec env (m14 t) 13 i1 u1 w1 u1' w1', ld ta4 va] ++ [e, wt v w, fn .tcAfter, r]) <+: rs := by
    simpa using hp
  refine ⟨va, a, hva, pos_of hp' (by rw [h13]; simp [posFrom, bp, ht, ld]), ?_⟩
  -- the meeting is the record's
  have hget : rs[17 + o0 t]? = some r := by
    rw [prefix_get hp' (by simp only [List.length_append, List.length_cons, List.length_nil, h13]; omega),
      List.getElem?_append_right (by omega), h13]
    simp [show 17 + o0 t - (12 + o0 t) = 5 by omega]
  have hx := ownAt_of_mem (runs := fun _ : Unit => rs) (t := ()) hm
  simp only [ownAt, hget, Option.bind_some] at hx
  rcases hr with ⟨i, u0, w0, ls, x, m, rfl⟩ | ⟨i, ls, x, m, rfl⟩
  · rcases kk with _ | _ | _ | kk <;> rcases j with _ | _ | j <;>
      simp [tld, sync] at hx
    exact hx.2.1.symm
  · rcases kk with _ | _ | kk <;> rcases j with _ | j <;> simp [tldBad] at hx
    exact hx.2.1.symm

/-- **A warp-0 lane's free's meeting** (record `27 + o0 t`, held or failed) offers line 28 and `nCols` 32 with the
address its load of `taddr` (record `bp 0 t + 1`) gave its register (`Step.tcStep`). -/
theorem free_offer {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {kk j : Nat} {l : Loc} {o : Offer} {y : Offers}
    (hm : (27 + o0 t, kk, j, Ev.meet l o y) ∈ positions rs) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      o = ⟨28, Nat.pair 32 a⟩ := by
  have hl := (positions_prefix (List.prefix_refl _) hm).2
  -- the run passes its second `bar.sync 0`, then its free's record, held or failed
  obtain ⟨a, rs1, i, u0, w0, u, w, r, hS, hp, hr⟩ : ∃ a rs1 i u0 w0 u w r, S27 env t a rs1 ∧
      rs1 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, r] <+: rs ∧
      ((∃ i' u0' w0' cs v u', r = dealloc env t i' u0' w0' a cs v u') ∨
        ∃ i', r = met1 env 5 28 (Nat.pair 32 a) i') := by
    rcases (upto0 hA ht).free (by omega) with
      ⟨a, rs2, ⟨rs1, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, -, rfl⟩, hp⟩ |
      ⟨a, rs1, i, u0, w0, u, w, i', hS, rfl⟩
    · exact ⟨a, rs1, i, u0, w0, u, w, _, hS, hp, .inl ⟨i', u0', w0', cs, v, u', rfl⟩⟩
    · exact ⟨a, rs1, i, u0, w0, u, w, _, hS, List.prefix_refl _, .inr ⟨i', rfl⟩⟩
  -- the address's load lies in `S27`'s records, through `L19` and `B15`
  obtain ⟨rs2, m, i1, u1, w1, vp, np, ls, ⟨rs3, v3, w3, i3, u3, w3', ls3, x3, hB, -, -, rfl⟩, -, -, rfl⟩ := hS
  obtain ⟨rs4, i4, u4, w4, u4', w4', va, hF, hva, rfl⟩ := hB
  have h13 := hF.shaped.2
  simp only [ht, ↓reduceIte] at h13
  have hp' : rs4 ++ ([barRec env (m14 t) 13 i4 u4 w4 u4' w4', ld ta4 va] ++
      ([e, wt v3 w3, fn .tcAfter, tld env (a % 2 ^ 32) i3 u3 w3' ls3 x3 m] ++
      [twt env i1 u1 w1, ld p8 vp, e, e, e, st ls (m % 2 ^ 32), fn .tcBefore] ++
      [barRec env 4 26 i u0 w0 u w, fn .tcAfter, r])) <+: rs := by
    simpa using hp
  refine ⟨va, a, hva, pos_of hp' (by rw [h13]; simp [posFrom, bp, ht, ld]), ?_⟩
  -- the meeting is the record's
  have hget : rs[27 + o0 t]? = some r := by
    rw [prefix_get hp' (by simp only [List.length_append, List.length_cons, List.length_nil, h13]; omega),
      List.getElem?_append_right (by omega), h13]
    simp [show 27 + o0 t - (12 + o0 t) = 15 by omega]
  have hx := ownAt_of_mem (runs := fun _ : Unit => rs) (t := ()) hm
  simp only [ownAt, hget, Option.bind_some] at hx
  rcases hr with ⟨i', u0', w0', cs, v, u', rfl⟩ | ⟨i', rfl⟩
  · rcases kk with _ | _ | _ | kk <;> rcases j with _ | _ | j <;> by_cases h0 : t = 0 <;>
      simp [dealloc, sync, h0] at hx <;> exact hx.2.1.symm
  · rcases kk with _ | _ | kk <;> rcases j with _ | j <;> simp [met1] at hx
    exact hx.2.1.symm

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
  (hd : decodeKernelText text = .ok d) (h : X.Admitted)
include hA hx hd h

/-- **The granted unit**: some `b < 16` such that every thread's load of `taddr` (record `bp 0 t + 1`) gives its
register `32·b`. Where lane 0's run passed its allocation, the unit it took: its store of the address is what every
load returns (`taddr_val`), and its columns are cells (`span_lt`). Else no thread loaded: a load follows its thread's
first `bar.sync 0`, whose wait brings lane 0's arrival there, after its allocation (`arr_at`). -/
theorem grant_unit : ∃ b < 16, ∀ (t : Th fill out) (r : E) (va : Val),
    X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b := by
  obtain ⟨t0, h00⟩ : ∃ t0 : Th fill out, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨k0, s0, hs0⟩ := hA t0
  by_cases hl : 14 ≤ (runs t0).length
  · rcases (upto0 hs0 (by omega)).a4 (by omega) with ⟨rs0, ⟨ii, u0, w0, b, v, u, cs, w, w', hc, rfl⟩, hp⟩ | ⟨i, hi⟩
    · have hlt := span_lt (hc h00).2
      have hg : (3, 4, 0, Ev.acc ⟨ta4, .write .weak (32 * b)⟩) ∈ positions (runs t0) :=
        (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant, h00])).1
      obtain ⟨g, hge⟩ := hx.own_event (ownAt_of_mem hg)
      norm_num at hlt
      refine ⟨b % 134217728, by omega, fun t r va hr n hn => ?_⟩
      rw [taddr_val hA hx hd h h00 hge hr] at hn
      simp only [Loaded] at hn
      norm_num at hn
      omega
    · rw [hi] at hl; simp at hl
  · refine ⟨0, by norm_num, fun t r va hr n hn => ?_⟩
    exfalso
    have hlt := hx.upTo.own_lt hr
    obtain ⟨-, bw, w, -, -, hbw⟩ := bar_at hA hx hd h t (m := 0) (by norm_num) (by omega)
    obtain ⟨a0, ha0, -⟩ := arr_at hA hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw⟩ t0
    have := hx.upTo.own_lt ha0
    rw [show bp 0 t0.2 = 13 by simp [bp, o0, h00]] at this
    omega

/-- **A thread's loads decide no step away** (`Steps`) at the granted unit: its load of `taddr` is its record
`bp 0 t + 1` (`Shape`), which gives its register `32·b`; its load of the output pointer returns the argument
(`out_num`). -/
theorem load_steps {b : Nat} (hb16 : b < 16) (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    (t : Th fill out) : ∀ r ∈ runs t, Steps (launch fill out) d b r := by
  intro r hr fp v n hfp hrv hn
  subst hrv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨e', he⟩ := hx.own_event (ownAt_of_mem (mem_positions hi))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
  rcases hfp with rfl | rfl
  · obtain ⟨i', j, hii, -, hsh⟩ := own_shape hA hx he
    rw [← (Prod.mk.inj hii).2] at hsh
    have hne1 : ta4 ≠ q4 := by decide
    have hne2 : ta4 ≠ p8 := by decide
    have hi1 : i = bp 0 t.2 + 1 := by
      clear hd
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | contradiction
        | (have hy := ‹Ev.acc _ = Ev.acc _›; simp [hne1, hne2] at hy; done)
        | (simp only [bp]; split_ifs <;> omega)
    subst hi1
    rw [show ta4.length = 4 from rfl] at hn ⊢
    have h32 := hb t e' v he n hn
    simp only [pick, ↓reduceIte, Loaded]
    norm_num
    omega
  · have hne : p8 ≠ ta4 := by decide
    rw [show p8.length = 8 from rfl] at hn ⊢
    have hnp := out_num hA hx hd h he hn
    simp only [pick, hne, ↓reduceIte, inits_p8 hd, Loaded]
    rw [hnp, Nat.mod_mod]

/-- **Every meeting is its warp's meeting `m`, offering `offers`' `m`th** at the granted unit: by its position's shape
(`shape`), the `tcgen05.ld`'s offering the address its lane loaded (`run_offer`), the granted one. -/
theorem meet_offer {b : Nat} (hb16 : b < 16) (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    {t : Th fill out} {i k j : Nat} {l : Loc} {o : Offer} {y : Offers} (hm : ownAt runs t i k j = some (.meet l o y)) :
    ∃ m, l = .meet t.1 ((t.2 : Nat) / 32) m ∧ (offers b ((t.2 : Nat) / 32))[m]? = some o := by
  obtain ⟨k', s, hs⟩ := hA t
  have hldo : (t.2 : Nat) < 32 → i = 17 + o0 t.2 → o = ⟨18, 32 * b⟩ := by
    intro ht hi
    subst hi
    obtain ⟨va, a, hva, hpos, ho⟩ := run_offer hs ht (ownAt_mem hm)
    obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hpos)
    rw [ho, hb t r va hr a hva, Nat.mod_eq_of_lt (show 32 * b < 2 ^ 32 by norm_num; omega)]
  have hfree : (t.2 : Nat) < 32 → i = 27 + o0 t.2 → o = ⟨28, Nat.pair 32 (32 * b)⟩ := by
    intro ht hi
    subst hi
    obtain ⟨va, a, hva, hpos, ho⟩ := free_offer hs ht (ownAt_mem hm)
    obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hpos)
    rw [ho, hb t r va hr a hva]
  have hsh := (shape hs).1 _ _ _ _ (ownAt_mem hm)
  clear hd
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
  cases_type* Or And Exists
  all_goals subst_vars
  all_goals first
    | contradiction
    | (obtain ⟨rfl, rfl, rfl⟩ := Ev.meet.inj ‹Ev.meet _ _ _ = Ev.meet _ _ _›
       refine ⟨_, rfl, ?_⟩
       rcases Nat.lt_or_ge (t.2 : Nat) 32 with hw | hw
       · first
           | (rw [hldo hw rfl]; simp [offers, hw])
           | (rw [hfree hw rfl]; simp [offers, hw])
           | (simp [offers, hw]; done)
           | (exfalso; omega)
       · first
           | (simp [offers, Nat.not_lt.2 hw]; done)
           | (exfalso; omega))

/-- **No thread is faulted** where the runs meet their instances (`Prog.Met`): every meeting at a location offers its
warp's `m`th offer (`meet_offer`), so each instance holds that offer alone and passes its checks, while a faulted
thread's last record is a failed meeting (`fault_last`). -/
theorem no_fault (hmet : ((launch fill out).prog d).Met runs) {b : Nat} (hb16 : b < 16)
    (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    (t : Th fill out) {s : TState Reg} (hAs : A ((launch fill out).env d t.1 t.2) t.2 s (runs t)) :
    s.fault = false := by
  cases hf : s.fault
  · rfl
  · exfalso
    obtain ⟨rs0, m, c, x, i, hc, hr⟩ := fault_last hAs hf
    obtain ⟨kk, l, hm⟩ : ∃ kk l, ownAt runs t rs0.length kk 0 = some (.meet l ⟨c, x⟩ i) := by
      rcases hr with hr | ⟨rfl, ls, y, n, hr⟩
      · exact ⟨0, ((launch fill out).env d t.1 t.2).meet m, by simp [ownAt, hr, met1]⟩
      · exact ⟨1, ((launch fill out).env d t.1 t.2).meet 2, by simp [ownAt, hr, tldBad]⟩
    obtain ⟨m', hl, ho⟩ := meet_offer hA hx hd h hb16 hb hm
    have hall : ∀ p : Offer → Bool, p ⟨c, x⟩ = true → i.all p = true := fun p hp =>
      Prog.Met.all hmet hm fun t' i' k' j' o' y' h' => by
        obtain ⟨m'', hl', ho'⟩ := meet_offer hA hx hd h hb16 hb h'
        rw [hl] at hl'
        obtain ⟨-, hw, rfl⟩ := Loc.meet.inj hl'
        rw [← hw, ho] at ho'
        cases ho'
        exact hp
    rw [hall (·.site == c) (by simp), hall (·.arg == x) (by simp)] at hc
    simp at hc

end Exec

/-- **No thread is stuck** (`¬Prog.Undefined`), for every launch of the kernel's one CTA of 64 threads (`launch`) the
contract admits (`KLaunch.Admits`, met by `admits`) whose output allocation is 4-aligned with room for 32 words: in an
admitted execution of runs of the launch's threads
(`Prog.Runs`: stopped anywhere, meeting their instances), every thread's loads decide no step away at the granted unit
(`grant_unit`, `load_steps`) and no meeting failed (`no_fault`), so each thread not exited has a step
(`th_progress`). -/
theorem defined {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc}
    (hℓ : (launch fill out).Admits d) (hroom : 128 ≤ out.size) (hal : out.base % 4 = 0) :
    ¬((launch fill out).prog d).Undefined := by
  rintro ⟨runs, ⟨hrun, hmet, -⟩, hstuck, E, X, hx, hadm⟩
  have hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th) := fun th => by
    obtain ⟨s, g⟩ := hrun th
    exact ⟨_, s, th_ann hd th g⟩
  obtain ⟨b, hb16, hb⟩ := grant_unit hA hx hd hadm
  refine Prog.not_stuck (fun th => (th_annot hd th).inv) (fun th s hAs hxs => ?_) hstuck
  obtain ⟨r, s', hv, -⟩ := th_progress hd (out_words hd hℓ hroom hal) th hb16 hAs
    (load_steps hA hx hd hadm hb16 hb th) (no_fault hA hx hd hadm hmet hb16 hb th hAs) hxs
  exact ⟨r, s', hv⟩

/-- **The contract admits the launches `defined` covers**, so its premises can be met: one CTA of 64 threads, any fill
word below `2^32` (the second parameter's 4 bytes) and any output allocation below the shared window (`sharedGeneric`),
where a generic address names no declared variable's byte (`KDecoded.Is.locateIn_eq`). -/
theorem admits {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} (hfill : fill < 2 ^ 32)
    (hout : out.base + out.size ≤ sharedGeneric) : (launch fill out).Admits d := by
  have hD := KDecoded.is_of decoded hd
  have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
  have hsg : sharedGeneric = 2 ^ 40 := rfl
  refine ⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q n h => ?_,
    fun A hA => ?_, fun k k' A A' hk hk' hne => ?_, fun A hA c' t' n h1 h2 => ?_, by simp [KLaunch.line],
    by simp [KLaunch.line], KLaunch.implicit rfl hD.cluster (by rw [hdirs]; rfl)⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> omega
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    omega
  · rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all [KLaunch.line]
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    rw [hD.locateIn_eq (.inl rfl), ite_eq_right (by omega)]

#print axioms defined
#print axioms admits

end Lachesis.MmaHandoff
