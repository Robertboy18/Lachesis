import Proofs.Kit.Realizable.LaneAlloc

/-!
# Preparing a lane at a rendezvous

The CTA barrier's name is already bounded and its successful count check
fixes the target. In a synchronous product, recompute the result using the
registers actually supplied.
-/

namespace Lachesis.Realizable.Lane

open Front

section Operands

variable {d : KDecoded} {env : Env Reg Loc} {s : TState Reg}
  {r : StepOut Loc} {z : TState Reg} {M : Mem} {ins : Offers}

theorem barrier {b n wait id k count}
    (line : Live env s (.bar b n wait)) (hm : M.Ok)
    (hb : s.barId env b = some id) (hn : s.val env n = some k)
    (hc : env.barCount (k % 2 ^ 32) wait = some count) :
    Prepared d env s (.bar b n wait) id.val ins M := by
  have hi : (⟨id.val % 16,Nat.mod_lt _ (by decide)⟩ : Fin 16) = id :=
    Fin.ext (Nat.mod_eq_of_lt id.isLt)
  have he : Batch.target env.ctaSize (k % 2 ^ 32) = count := by
    unfold Env.barCount at hc
    unfold Batch.target
    split_ifs at hc ⊢ <;> simp_all only [Option.some.injEq]
  apply posted hm false
  intro a w
  simp only [duty,hn,Option.getD_some,hi,he,Tail]
  intro u v
  refine reply line (fullMask rfl) ((ins,a,w),u,v) (s' := some s) ?_ ?_ ?_
  · simp only [Instr.step,hb,hn,hc,Option.bind_eq_bind,Option.bind_some,check]
  · cases wait <;> simp [Quiet,barEvs]
  · rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 500000 in
theorem product {elt acc ds as_ bs cs mt ws}
    (line : Live env s (.mmaSync elt acc ds as_ bs cs))
    (h : Instr.step env s (.mmaSync elt acc ds as_ bs cs) (mt,ws) = some (r,z)) :
    ∃ x, legal env s x (.mmaSync elt acc ds as_ bs cs) ∧
      ∀ ins (M : Mem), M.Ok → Prepared d env s (.mmaSync elt acc ds as_ bs cs) x ins M := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨f,hf,_,⟨hd,ha,hb,hc,_⟩,xs,hxs,_,_,ys,hys,_⟩ := h
  have he : (Numerics.Key.sync elt acc env.arch).check = .ok f := by
    cases ho : (Numerics.Key.sync elt acc env.arch).check <;> simp [ho,Except.toOption] at hf
    rw [hf]
  refine ⟨ys.foldr (fun x a => bits x 0 32 + 2 ^ 32 * a) 0,trivial,?_⟩
  intro ins M hm
  obtain ⟨ws',hlen,hbound,hok⟩ := sync_words env elt acc he xs ins
  have hg := (Option.guard_eq_some' (p := ds.length = acc.bits / 8 ∧ as_.length = 4 ∧
      bs.length = 2 ∧ cs.length = acc.bits / 8 ∧ ws'.length = 4 ∧ ∀ v ∈ ws', v < 2 ^ acc.bits) ()
    ).mpr ⟨hd,ha,hb,hc,hlen,hbound⟩
  have hg' := (Option.guard_eq_some' ()).mpr hok
  let outs := if acc.bits = 32 then ws' else [cat 16 (ws'.getD 1 0) (ws'.getD 0 0),
    cat 16 (ws'.getD 3 0) (ws'.getD 2 0)]
  let next := (mmaSyncOuts env (.sync elt acc env.arch) f xs ins).map fun _ =>
    (ds.zip outs).foldl (fun t p => t.set p.1 p.2) s
  apply posted hm false
  intro a w
  apply instant
  refine reply line (fullMask rfl) ((ins,a,w),ws') (s' := next) ?_ (by simp [Quiet]) ?_
  · simp only [Instr.step,hf,hg,hxs,hg',hys,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro z hz
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact Single.registerClocks Prod.fst Prod.snd (ds.zip outs) s

end Operands

/-! ## Tensor Memory work before the rendezvous

The unit is determined as soon as the lane arrives. Its reads see the
memory of that arrival and its writes can change only cells. Even a
failed meeting includes the same unit. -/

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {M : Mem} {ins : Offers}

private theorem issue {env : Env Reg Loc} {i : Instr Reg} {x : Nat} {z : TState Reg}
    {tag : AsyncOp} {u : List (Access Loc Nat .unit)}
    (line : Live env s i) (hm : M.Ok) (mask : i.mask = some (.imm full))
    (arg : check env x ins i = ArgOk x ins) (action : duty env s x i = .immediate)
    (time : z.meets = s.meets ∧ z.clu = s.clu + tick i) (tagged : ∀ n, tag ≠ .tryCancel n)
    (make : ∀ a w, ∃ q : Choice i,
      Instr.step env s i q = tcIssue env s i x (ins,a,w) tag u z)
    (sorted : unitSteps u = u.map (effect (unitRead u)))
    (scan : Scan d M (u.map (effect (unitRead u))))
    (cells : ∀ b ∈ u, b.fp.Nodup ∧ ∀ l ∈ b.fp, Cell l) :
    Prepared d env s i x ins M := by
  have keep := keeps (es := unitSteps u) hm (fun l => ¬ Cell l) (by
    intro e he _
    rw [sorted] at he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact ⟨(cells b hb).1,fun l hl h => h ((cells b hb).2 l hl)⟩)
  have stages' (ys : List (List (Ev Loc))) :
      stages ⟨[.issue tag] :: ys,[u]⟩ = [unitSteps u] ++ rows ys := by
    simp [stages,rows,ownStep]
  refine ⟨[unitSteps u],by simpa [sorted] using scan,
    by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using keep.1,
    by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using keep.2,?_⟩
  rw [arg]
  split
  · rename_i yes
    refine ⟨false,fun a w => ?_⟩
    rw [action]
    apply instant
    obtain ⟨q,hq⟩ := make a w
    simp [tcIssue,meetStep,mask,TState.val,guard,full,yes] at hq
    refine ⟨_,_,⟨line q hq,?_,?_,stages' _,rfl⟩,.inr ⟨congrArg (· + 1) time.1,time.2⟩⟩
    · simp [syncEvs,meetEv]
    · simp [syncEvs,meetEv,fun n => Ne.symm (tagged n)]
  · rename_i no
    obtain ⟨q,hq⟩ := make .leftover .leftover
    simp [tcIssue,meetStep,mask,TState.val,guard,full,no] at hq
    refine ⟨_,_,⟨line q hq,?_,?_,stages' _,rfl⟩,rfl,rfl⟩
    · simp [meetEv]
    · simp [meetEv,fun n => Ne.symm (tagged n)]

theorem loadCells (hm : M.Ok) {sh ds addr o h a ls}
    (line : Live (ℓ.env d c t) s (.tcLd sh ds addr o h))
    (ha : s.val (ℓ.env d c t) addr = some a)
    (he : (ℓ.env d c t).tcCells sh ds.length ((a + o) % 2 ^ 32) h = some ls) :
    Prepared d (ℓ.env d c t) s (.tcLd sh ds addr o h) ((a + o) % 2 ^ 32) ins M := by
  obtain ⟨hl,hw⟩ := Layout.tcCells he
  obtain ⟨cs,hcs,hreg,hread⟩ := elements (d := d) (xs := ls) (w := .sp .tmem) hm 4
    (fun l => [l]) (by simpa using hw)
  have hg := (Option.guard_eq_some' (p := cs.length = ds.length ∧ ∀ p ∈ cs, Loaded 4 p.1 p.2)
    ()).mpr ⟨hcs.trans hl,hreg⟩
  let u : List (Access Loc Nat .unit) := (ls.zip cs).map fun p =>
    ⟨[p.1],.read .weak (.feed .tmem) p.2.1⟩
  have time := Single.registerClocks Prod.fst (fun p => p.2.2) (ds.zip cs) s
  refine issue (tag := .tcLd) (u := u) line hm rfl rfl rfl time (by simp) ?_ ?_ ?_ ?_
  · intro a w
    refine ⟨((ins,a,w),cs),?_⟩
    simp only [Instr.step,ha,he,hg,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simpa using Single.grouped (xs := u) (ys := []) (by
        intro b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rfl)
      (by simp) (Or.inl (rfl : 1 = 1))
  · apply Single.reads
    intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨Single.okRead (hread p hp) rfl rfl,rfl⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨by simp,fun l hl => by
      obtain rfl := List.mem_singleton.mp hl
      exact hw _ (List.of_mem_zip hp).1⟩

theorem storeCells (hm : M.Ok) {sh addr o h xs a ls ws}
    (line : Live (ℓ.env d c t) s (.tcSt sh addr o h xs))
    (ha : s.val (ℓ.env d c t) addr = some a)
    (he : (ℓ.env d c t).tcCells sh xs.length ((a + o) % 2 ^ 32) h = some ls)
    (hx : xs.mapM (s.val (ℓ.env d c t)) = some ws) :
    Prepared d (ℓ.env d c t) s (.tcSt sh addr o h xs) ((a + o) % 2 ^ 32) ins M := by
  have hw := (Layout.tcCells he).2
  let u : List (Access Loc Nat .unit) := (ls.zip ws).map fun p =>
    ⟨[p.1],.write .weak (p.2 % 2 ^ 32)⟩
  refine issue (tag := .tcSt) (u := u) (z := s) line hm rfl rfl rfl ⟨rfl,rfl⟩ (by simp) ?_ ?_ ?_ ?_
  · intro a w
    refine ⟨(ins,a,w),?_⟩
    simp only [Instr.step,ha,he,hx,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simpa using Single.grouped (xs := []) (ys := u) (by simp)
      (by
        intro b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rfl) (Or.inr (rfl : 2 = 2))
  · apply writeList
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨rfl,rfl⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨by simp,fun l hl => by
      obtain rfl := List.mem_singleton.mp hl
      exact hw _ (List.of_mem_zip hp).1⟩

/-! ## Matrix rows supplied by the meeting

The address check is on the actual instance. When a supplier is absent,
there is no row access and the lane faults after synchronization. Where
all rows are present, loads read them at the end of the meeting. -/

private theorem stage {A : Type} {xs : List A} (hn : M.Ok)
    (f : A → Access Loc Empty .thread)
    (hs : Scan d M ((xs.map f).map (effect Empty.elim)))
    (hb : ∀ x ∈ xs, (f x).fp.Nodup ∧ ∀ l ∈ (f x).fp, Layout.Data (.sp .shared) l) :
    let ys := [xs.map fun x => Ev.acc (f x)]
    Quiet ys ∧ Scan d M (rows ys).flatten ∧
      let L := (rows ys).flatten.foldl Effect.advance M
      L.Ok ∧ ∀ c b, L (.bar c b) = M (.bar c b) := by
  have he : (rows [xs.map fun x => Ev.acc (f x)]).flatten =
      (xs.map f).map (effect Empty.elim) := by
    clear hs hb
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg (List.cons (effect Empty.elim (f x))) ih
  obtain ⟨ok,hk⟩ := keeps (es := (xs.map f).map (effect Empty.elim)) hn
    (fun l => ∃ c b, l = .bar c b) (by
      intro e hm _
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      refine ⟨(hb x hx).1,?_⟩
      rintro l hl ⟨i,j,rfl⟩
      obtain ⟨_,h⟩ := ((hb x hx).2 _ hl).byte (by decide)
      simp at h)
  dsimp only
  rw [he]
  exact ⟨by simp [Quiet],hs,ok,fun i j => hk _ ⟨i,j,rfl⟩⟩

theorem loadMatrix (geo : Layout.Facts ℓ d) (hm : M.Ok) {tr ds addr x cs}
    (line : Live (ℓ.env d c t) s (.ldmatrix tr ds addr))
    (ha : s.val (ℓ.env d c t) addr = some x)
    (guarded : ds.length ∈ [1,2,4] ∧ (cs : List (Val × Nat)).length = 2 * ds.length ∧
      ∀ p ∈ cs, Loaded 2 p.1 p.2) :
    Prepared d (ℓ.env d c t) s (.ldmatrix tr ds addr) x ins M := by
  apply posted hm false
  intro a w
  cases he : (ℓ.env d c t).matrixCells tr ds.length ins with
  | none =>
    have hg := (Option.guard_eq_some' ()).mpr guarded
    apply instant
    refine reply line (fullMask rfl) ((ins,a,w),cs) (s' := none) ?_ (by simp [Quiet]) (by simp)
    simp only [Instr.step,hg,ha,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨hl,hw⟩ := geo.matrixCells he
    intro N hn
    obtain ⟨cs',hlen,hreg,hread⟩ := elements (d := d) (xs := ls) (w := .sp .shared) hn 2 id
      (fun fp hp => (hw fp hp).2.2)
    have hg := (Option.guard_eq_some' (p := ds.length ∈ [1,2,4] ∧ cs'.length = 2 * ds.length ∧
      ∀ p ∈ cs', Loaded 2 p.1 p.2) ()).mpr ⟨guarded.1,hlen.trans hl,hreg⟩
    let f := fun (p : List Loc × Val × Nat) =>
      (⟨p.1,.read .weak .ret p.2.1⟩ : Access Loc Empty .thread)
    have scan : Scan d N (((ls.zip cs').map f).map (effect Empty.elim)) := by
      apply Single.reads
      intro e he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨Single.okRead (hread p hp) rfl rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage hn f scan (fun p hp =>
      ⟨(hw _ (List.of_mem_zip hp).1).1,(hw _ (List.of_mem_zip hp).1).2.2⟩)
    let pack := fun (p : Reg × Nat) =>
      cat 16 (cs'.getD (2 * p.2 + 1) (.num 0,0)).2 (cs'.getD (2 * p.2) (.num 0,0)).2
    let z := ds.zipIdx.foldl (fun t p => t.set p.1 (pack p)) s
    refine ⟨_,?_,good⟩
    refine reply line (fullMask rfl) ((ins,a,w),cs') (s' := some z) ?_ quiet ?_
    · simp only [Instr.step,hg,ha,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact Single.registerClocks Prod.fst pack ds.zipIdx s

theorem storeMatrix (geo : Layout.Facts ℓ d) (hm : M.Ok) {tr addr xs x vs}
    (line : Live (ℓ.env d c t) s (.stmatrix tr addr xs))
    (ha : s.val (ℓ.env d c t) addr = some x) (hlen : xs.length ∈ [1,2,4])
    (hx : xs.mapM (s.val (ℓ.env d c t)) = some vs) :
    Prepared d (ℓ.env d c t) s (.stmatrix tr addr xs) x ins M := by
  have hg := (Option.guard_eq_some' ()).mpr hlen
  apply posted hm false
  intro a w
  cases he : (ℓ.env d c t).matrixCells tr xs.length ins with
  | none =>
    apply instant
    refine reply line (fullMask rfl) (ins,a,w) (s' := none) ?_ (by simp [Quiet]) (by simp)
    simp only [Instr.step,hg,hx,ha,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨_,hw⟩ := geo.matrixCells he
    intro N hn
    let ws := vs.flatMap fun w => [bits w 0 16,bits w 16 16]
    let f := fun (p : List Loc × Nat) => (⟨p.1,.write .weak p.2⟩ : Access Loc Empty .thread)
    have scan : Scan d N (((ls.zip ws).map f).map (effect Empty.elim)) := by
      apply writeList
      intro b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage hn f scan (fun p hp =>
      ⟨(hw _ (List.of_mem_zip hp).1).1,(hw _ (List.of_mem_zip hp).1).2.2⟩)
    refine ⟨_,?_,good⟩
    refine reply line (fullMask rfl) (ins,a,w) (s' := some s) ?_ quiet ?_
    · simp only [Instr.step,hg,hx,ha,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

/-! ## Preparing an active meeting

Extract the offer from an existing step, before choosing a new meeting
instance. A proposed election result still satisfies the local guards.
The elected value actually received is determined by the new instance. -/

set_option maxHeartbeats 1200000 in
theorem prepare {ℓ : KLaunch} {d : KDecoded} (geo : Layout.Facts ℓ d)
    {c t : Nat} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}
    (line : (ℓ.env d c t).code[s.pc]? = some (g,i))
    (on_ : g.eval (ℓ.env d c t) s = some true) (mask : i.mask ≠ none)
    (hv : Valid (ℓ.env d c t) s r z) :
    ∃ x, legal (ℓ.env d c t) s x i ∧
      ∀ ins (M : Mem), M.Ok → Prepared d (ℓ.env d c t) s i x ins M := by
  unfold Valid at hv
  rw [line] at hv
  obtain ⟨q,h⟩ := hv
  simp only [step,on_,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.guard_eq_some',ite_true] at h
  obtain ⟨_,hf,h⟩ := h
  have live : Live (ℓ.env d c t) s i := by
    intro q r z he
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,on_,he]⟩
  cases i <;> try exact (mask rfl).elim
  case bar =>
    obtain ⟨mt,u,v⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨id,hb,k,hn,_,hc,_⟩ := h
    exact ⟨id.val,⟨k,hn,Option.isSome_iff_exists.mpr ⟨_,hc⟩⟩,fun _ _ hm => barrier live hm hb hn hc⟩
  case cluArrive o =>
    obtain ⟨mt,u⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w
    apply update _ ((ℓ.env d c t).round (s.clu / 2)) (.strong (.relaxed,o) .cluster) .rendezvousArrive
      (fun _ _ h => by cases h)
    intro v
    refine reply live (fullMask rfl) ((ins,a,w),v)
      (s' := some { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case cluWait =>
    obtain ⟨mt,v⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w v
    refine reply live (fullMask rfl) ((ins,a,w),v)
      (s' := some { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case barWarp =>
    simp only [Instr.step] at h
    refine ⟨0,trivial,?_⟩
    intro ins M hm
    apply posted hm true
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some s) rfl (by simp [Quiet]) ?_
    rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩
  case shfl md dst p src y z m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,v,hv,u,hu,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,?_⟩
    intro ins M hm
    let pair := shflSrc md (ℓ.env d c t).lane v u
    let next := (ins ⟨pair.1 % 32,Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set dst o.arg).set p (if pair.2 then 1 else 0)
    apply posted hm false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := next) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,hv,hu,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · intro z hz
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
      exact ⟨rfl,rfl⟩
  case vote md dst src neg m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨if ((x != 0) != neg) then 1 else 0,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some (s.set dst (voteOf md ins)))
      ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case redux op dst src m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some (s.set dst (reduxOf op ins)))
      ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case elect dst p m =>
    obtain ⟨mt,x⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_,he,h⟩ := h
    refine ⟨x,trivial,?_⟩
    intro ins M hm
    let l := ((List.finRange 32).findSome? fun j => (ins j).map (·.arg)).getD x
    let next := { (s.set dst l).set p (if l = (ℓ.env d c t).lane.val then 1 else 0)
      with elected := some l }
    apply posted hm false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) ((ins,a,w),x) (s' := some next) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case alloc =>
    obtain ⟨mt,v,b,u,w,w',pv,blk⟩ := q
    exact allocate geo live h
  case dealloc =>
    obtain ⟨mt,v,u,v₁,blk⟩ := q
    exact free geo live h
  case relinquish =>
    exact ⟨0,trivial,fun _ _ hm => relinquish hm live⟩
  case tcLd =>
    obtain ⟨mt,cs⟩ := q
    obtain ⟨a,ha,_,he,_⟩ := tcLdStep_cases h
    exact ⟨_,trivial,fun _ _ hm => loadCells hm live ha he⟩
  case tcSt =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hx,_⟩ := h
    exact ⟨_,trivial,fun _ _ hm => storeCells hm live ha he hx⟩
  case tcWait b =>
    refine ⟨0,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w N hn
    refine ⟨[[.asyncWait (if b then .tcSt else .tcLd)]],?_,trivial,hn,fun _ _ => rfl⟩
    refine reply live (fullMask rfl) (ins,a,w) (s' := some s) rfl (by simp [Quiet]) ?_
    rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩
  case ldmatrix =>
    obtain ⟨mt,cs⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ hm => loadMatrix geo hm live hx hg⟩
  case stmatrix =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,_,hw,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ hm => storeMatrix geo hm live hx hg hw⟩
  case mmaSync =>
    obtain ⟨mt,ws⟩ := q
    exact product live h
  case setmaxnreg =>
    have hl : (ℓ.env d c t).wg = some (.wg c (t / 128)) := rfl
    refine ⟨0,trivial,?_⟩
    intro ins M hm
    apply posted hm false
    intro a w
    apply update _ (.wg c (t / 128)) .weak
      (.wg s.pc ((ℓ.env d c t).tid % 128) (ℓ.env d c t).wgLanes) (by simp)
    intro u
    refine reply live (fullMask rfl) ((ins,a,w),u) (s' := some s) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hl,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

end Lachesis.Realizable.Lane
