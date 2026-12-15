import Proofs.Kit.Barriers.Asserts.Observations

/-! # Induction over the lane's actual records -/

namespace Lachesis.Flow.Barriers.Walk.Intervals

variable {K L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {w : Intervals K} {p : Program} {inp : Inputs} {h : Frame} {x : Tape e rs}
  {n : Nat} {g : Guard Nat} {i : Instr Nat} {z : Site} {s : State}
  {a : Assignment K} {us v : List Nat}

theorem Recorded.advance (seen : w.Recorded a x n us)
    (le : a.number n ≤ a.number (n+1))
    (keep : a.number n = a.number (n+1) →
      us ⊆ v ∧ (w.Observes e (x.st n) → (x.st n).pc ∈ v)) :
    w.Recorded a x (n+1) v := by
  intro j hj got
  by_cases eq : j = n
  · subst j
    exact le.eq_or_lt.elim (fun e => .inr ⟨e,(keep e).2 got⟩) Or.inl
  rcases seen j (by omega) got with lt|⟨he,mem⟩
  · exact .inl (lt.trans_le le)
  rcases le.eq_or_lt with eq|lt
  · exact .inr ⟨he.trans eq,(keep eq).1 mem⟩
  exact .inl (he.trans_lt lt)

theorem Facts.site (F : w.Facts p inp h x a) (here : e.code[s.pc]? = some (g,i)) :
    ∃ z, p.sites[s.pc]? = some z := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have sz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp F.ready).1).1
  exact ⟨_,Array.getElem?_eq_getElem (by simpa [sz,F.code] using lt : s.pc < p.sites.size)⟩

variable [DecidableEq L] [DecidableEq K] {S : Space K}

theorem Reached.miss (r : w.Reached p S a x n) (F : w.Facts p inp h x a)
    (site : e.code[(x.st n).pc]? = some (g,i)) (atZ : p.sites[(x.st n).pc]? = some z)
    (off : z.active = false) (lt : n < rs.length) (live : (x.st (n+1)).fault = false) :
    w.Reached p S a x (n+1) := by
  obtain ⟨b,prior,zs,us,hb,agree,zeros,seen,mem⟩ := r
  have steps := x.step (List.getElem?_eq_getElem lt)
  have no : ¬(w.split i ∨ (w.sources i).isSome) :=
    fun h => Bool.false_ne_true (off.symm.trans (visible h F.ready site atZ))
  have eq : a.number n = a.number (n+1) := by
    simpa only [ite_eq_right (not_or.mp no).1] using F.change lt site
  obtain ⟨_,same,_,u,atU,next⟩ := inactive (inp := inp) F.code (Bool.and_eq_true_iff.mp F.ready).1
    steps live atZ off
  refine ⟨b,prior,zs,us,eq ▸ hb,?_,eq ▸ zeros,seen.advance eq.le ?_,?_⟩
  · simp only [Watch.next,atZ,atU,Option.map_some,Option.getD_some,next] at agree ⊢
    exact fun d hd => (same _ hd).trans (agree _ hd)
  · refine fun _ => ⟨List.Subset.refl _,?_⟩
    rintro ⟨_,_,hit,_,tested⟩
    cases site.symm.trans hit
    exact (no (.inr tested)).elim
  simpa only [trimmed,Watch.next,atZ,atU,Option.map_some,Option.getD_some,next,eq] using mem

theorem Facts.reached (F : w.Facts p inp h x a) (c : w.closed p inp h S)
    (le : n ≤ rs.length) (live : (x.st n).fault = false) :
    w.Reached p S a x n := by
  induction n with
  | zero =>
    refine ⟨bank h.kept,e.start,[],[],F.entry.2,by simp [x.start],by simp,
      by simp [Recorded],?_⟩
    rw [x.start,F.entry.1,F.first]
    exact Std.HashSet.mem_iff_contains.mpr (Bool.and_eq_true_iff.mp c).1
  | succ n ih =>
    have lt : n < rs.length := le
    have hv := x.step (List.getElem?_eq_getElem lt)
    obtain ⟨clean,g,i,site,facts⟩ := Warp.stepFacts hv
    have r := ih (Nat.le_of_lt lt) clean
    obtain ⟨z,atZ⟩ := F.site site
    by_cases active : z.active
    · obtain ⟨bs,zs,us,hb,zeros,seen,_,closed⟩ := r.here F c site atZ active
      have change := F.change lt site
      let b := bank bs
      have choice := hv
      unfold Valid at choice
      rw [site] at choice
      rcases post_of_step choice with ⟨hg,_⟩ | ⟨hg,_,skip⟩
      · have ne : branch b g ≠ some false := fun hn => by
          have := (hb.branch e hn).symm.trans hg
          contradiction
        obtain ⟨_,hu⟩ := F.supported (List.mem_of_getElem? site)
        have dest := dest_of_next hu hg (facts.pc live)
        have next := fun b (hs : Holds (a.value (a.number (n+1))) b (x.st n)) =>
          assign_holds F.window hs (F.correct _ le) (took site hg clean hv)
            (F.supplied lt live site atZ active hg) (facts.regs live)
        by_cases start : w.split i
        · rw [ite_eq_left start] at change
          obtain ⟨_,more,inK,same⟩ := change
          let curr := Snapshot.mk ⟨(x.st n).pc,bs⟩ (a.label (a.number n)) zs us
          let old := bank ((w.dropOld curr).move curr.frame).kept
          have pre : Holds (a.value (a.number (n+1))) old (x.st n) :=
            Shift.transfer (s := w.dropOld curr) (h := curr.frame) same hb
          refine ⟨_,_,[],[],next old pre,fun _ _ => rfl,by simp,
            seen.advance more.le (fun h => (more.ne h).elim),closed _ ?_⟩
          simp only [options,ne,ite_true,start,ite_false,b,F.code,List.size_toArray,dest]
          exact List.mem_append_left _ (List.mem_map_of_mem inK)
        rw [ite_eq_right start] at change
        have stable : Holds (a.value (a.number (n+1))) b (x.st n) := change ▸ hb
        let used := if (w.sources i).isSome then (x.st n).pc::us else us
        refine ⟨_,_,recordZero b g true zs,used,next b stable,fun _ _ => rfl,
          recordZero_valid stable (change ▸ zeros) hg,seen.advance change.le ?_,closed _ ?_⟩
        · intro eq
          constructor
          · unfold used
            split
            · exact List.subset_cons_of_subset _ (List.Subset.refl _)
            exact List.Subset.refl _
          rintro ⟨_,_,hit,_,tested⟩
          cases site.symm.trans hit
          simp [used,tested]
        simp only [options,ne,ite_false,start,b,F.code,List.size_toArray,dest,Bool.false_eq_true,change]
        exact List.mem_cons_self
      · have ne : branch b g ≠ some true := fun hn => by
          have := (hb.branch e hn).symm.trans hg
          contradiction
        have eq : a.number n = a.number (n+1) := by
          split at change
          · simp [change.1,Guard.eval] at hg
          exact change
        have adv : x.st (n+1) = (x.st n).adv := skip
        refine ⟨b,(x.st n).adv,recordZero b g false zs,us,eq ▸ hb.adv,by simp [adv],
          eq ▸ recordZero_valid hb zeros hg,seen.advance eq.le ?_,closed _ ?_⟩
        · refine fun _ => ⟨List.Subset.refl _,?_⟩
          rintro ⟨_,_,hit,taken,_⟩
          cases site.symm.trans hit
          cases hg.symm.trans taken
        simp only [options,ne,ite_false,b,adv,TState.adv,eq]
        split_ifs <;> simp
    exact r.miss F site atZ (by simpa using active) lt live

theorem Facts.observed {fuel : Nat} {srcs : List (Src Nat)}
    (F : w.Facts p inp h x a) (test : w.verified p inp h fuel)
    (le : n ≤ rs.length) (live : (x.st n).fault = false)
    (site : e.code[(x.st n).pc]? = some (g,i)) (on : g.eval e (x.st n) = some true)
    (query : w.sources i = some srcs) :
    let ρ := a.value (a.number n)
    ∃ zs ts, (∀ t ∈ zs, t.eval ρ = 0) ∧
      srcs.mapM ((x.st n).val e) = some (ts.map (Term.eval ρ)) ∧
      w.check (a.label (a.number n)) (x.st n).pc i zs ts ∧
      ∀ j, j < n → (x.st j).pc = (x.st n).pc → w.Observes e (x.st j) → a.number j < a.number n := by
  simp only [verified,Option.any_eq_true] at test
  obtain ⟨S,_,closed⟩ := test
  obtain ⟨z,atZ⟩ := F.site site
  have active := visible (.inr (by simp [query])) F.ready site atZ
  obtain ⟨bs,zs,us,hb,zeros,seen,ok,_⟩ := (F.reached closed le live).here F closed site atZ active
  simp only [accepts,query,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',
    Option.any_eq_true] at ok
  obtain ⟨⟨_,unused⟩,ts,read,pass⟩ :=
    ok.resolve_left fun hn => by have := (hb.branch e hn).symm.trans on; contradiction
  have good := (F.correct _ le).sound
  simp only [terms,Option.bind_eq_bind,Option.bind_eq_some_iff,F.window] at read
  obtain ⟨vs,values,eq⟩ := read
  obtain ⟨ns,args,defn⟩ := hb.reads (e := e) good values
  refine ⟨zs,ts,zeros,by rwa [values_eq defn eq] at args,pass,?_⟩
  intro j lt here found
  exact (seen j lt found).resolve_right fun h =>
    Bool.false_ne_true (unused.symm.trans (List.contains_iff_mem.mpr (here ▸ h.2)))

end Lachesis.Flow.Barriers.Walk.Intervals
