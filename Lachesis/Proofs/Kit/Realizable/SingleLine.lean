import Proofs.Kit.Realizable.Serial
import Proofs.Kit.Realizable.Front.LayoutArrays
import Proofs.Kit.Realizable.Products

/-!
# Serial choices for a single line

Re-evaluate the actual instruction after changing the values supplied
to it. The scan follows the issue order across destinations, and within
a unit follows the tiers of the order used by the realization proof.
-/

namespace Lachesis.Realizable.Single

open Front

variable {d : KDecoded} {M : Mem}

def Accepted (d : KDecoded) (M : Mem) (s : TState Reg) : Option (StepOut Loc × TState Reg) → Prop
  | some (r,z) => Serial d M r ∧ z.meets = s.meets ∧ z.clu = s.clu ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = 0
  | none => False

theorem okRead {R : Type} {p : Perf} {op : Op R p} {src : R → Val}
    {v : Val} {ls : List Loc} (hr : Mem.Read d M ls v)
    (rd : op.rv? = some v) (nb : op.blocks = false) :
    (effect src ⟨ls,op⟩).Ok d M := by
  constructor
  · intro y hy
    obtain rfl := Option.some.inj (rd.symm.trans hy)
    exact hr
  · exact fun h => by rw [nb] at h; cases h

theorem okWrite {R : Type} {p : Perf} {op : Op R p} {src : R → Val}
    {ls : List Loc} (rd : op.rv? = none) (nb : op.blocks = false) :
    (effect src ⟨ls,op⟩).Ok d M := by
  constructor
  · intro y hy
    cases rd.symm.trans hy
  · exact fun h => by rw [nb] at h; cases h

/-- Choose the values of a group of reads in one state. The auxiliary
payload may be, for example, the register value returned by a load. -/
theorem series {A B : Type} {xs : List A} {P : A → B → Prop} {Q : B → Prop}
    (h : ∀ x ∈ xs, ∃ y, P x y ∧ Q y) :
    ∃ ys, ys.length = xs.length ∧ (∀ y ∈ ys, Q y) ∧ ∀ z ∈ xs.zip ys, P z.1 z.2 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hp,hq⟩ := h x (by simp)
    obtain ⟨ys,hl,ha,hb⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y::ys,by simp [hl],by simpa [hq] using ha,by simpa [hp] using hb⟩

theorem reads {es : List Effect} (h : ∀ e ∈ es, e.Ok d M ∧ e.wv = none) : Scan d M es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨ok,eq⟩ := h e (by simp)
    rw [Scan,Effect.advance,eq]
    exact ⟨ok, ih fun z hz => h z (by simp [hz])⟩

theorem registerClocks {A : Type} (x : A → Reg) (f : A → Nat) (xs : List A) (s : TState Reg) :
    (xs.foldl (fun z a => z.set (x a) (f a)) s).meets = s.meets ∧
    (xs.foldl (fun z a => z.set (x a) (f a)) s).clu = s.clu := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact ih _

/-- A stage consisting just of unit issues contributes no accesses of
its own to the scan. -/
theorem issues {i : AsyncOp} {us : List (List (Access Loc Nat .unit))}
    (h : Scan d M (us.flatMap unitSteps)) :
    Serial d M ⟨[us.map fun _ => .issue i],us⟩ := by
  have he : (us.map fun _ => Ev.issue (L := Loc) i).filterMap ownStep = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simpa only [Serial,steps,List.flatten_cons,List.flatten_nil,List.append_nil,he] using h

private theorem blockTier {bs : List (Access Loc Nat .unit)} {t : Nat}
    (h : ∀ b ∈ bs, Real.tier b = t) (n : Nat) :
    bs.filter (fun b => Real.tier b == n) = if t = n then bs else [] := by
  split
  · rename_i he
    exact List.filter_eq_self.mpr fun a ha => beq_iff_eq.mpr ((h _ ha).trans he)
  · rename_i hn
    exact List.filter_eq_nil_iff.mpr fun a ha hy => hn ((h a ha).symm.trans (beq_iff_eq.mp hy))

/-- Operand reads followed by one tier of results (reduction elements
or an MMA result) are already in rank order. -/
theorem grouped {xs ys : List (Access Loc Nat .unit)} {j : Nat}
    (hx : ∀ b ∈ xs, Real.tier b = 0) (hy : ∀ b ∈ ys, Real.tier b = j)
    (hj : j = 1 ∨ j = 2) :
    unitSteps (xs ++ ys) = (xs ++ ys).map (effect (unitRead (xs ++ ys))) := by
  rcases hj with rfl | rfl <;>
    simp [unitSteps,byTier,List.range_succ,List.filter_append,blockTier hx,blockTier hy]

/-- Sequence the destinations, choosing fresh inputs for each, including
its signal after its writes. The response carried on each issue may
change, so we allow a new body function. -/
theorem destinations {A B : Type} {xs : List A} {ys : List B}
    {f : A × B → Option (List (Access Loc Nat .unit))} {us}
    (hm : M.Ok) (len : ys.length = xs.length) (hu : (xs.zip ys).mapM f = some us)
    (g : A × B → Option (List (Access Loc Nat .unit)) := f)
    (choose : ∀ x ∈ xs, ∀ y u, f (x,y) = some u → ∀ N : Mem, N.Ok →
      ∃ y' u', g (x,y') = some u' ∧ Scan d N (unitSteps u') ∧
        ((unitSteps u').foldl Effect.advance N).Ok) :
    ∃ ys' us', ys'.length = xs.length ∧ (xs.zip ys').mapM g = some us' ∧
      Scan d M (us'.flatMap unitSteps) := by
  induction xs generalizing M ys us with
  | nil => exact ⟨[],[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at hu
      obtain ⟨u,he,us,hu,_⟩ := hu
      obtain ⟨y',u',he',hscan,hnext⟩ := choose x (by simp) y u he M hm
      obtain ⟨ys',us',len',hu',hs⟩ := ih hnext len hu fun z hz => choose z (by simp [hz])
      refine ⟨y'::ys',u'::us',by simp [len'],?_,?_⟩
      · simp [List.mapM_cons,he',hu']
      · exact hscan.append hs

/-! ## Rechoosing multi-access operands

Loads and the MMA's source reads can take all their operands in one
state. For vector reductions choose each read after the preceding update. -/

variable {ℓ : KLaunch} {c t : Nat}

theorem read {ls : List Loc} {w : Win} (hm : M.Ok) (h : ∀ l ∈ ls, Layout.Data w l) :
    ∃ v, Mem.Read d M ls v :=
  Mem.read_exists hm (fun l hl => (h l hl).width d)

theorem stores (xs : List (List Loc × Nat)) (k : Nat) (sem : Strength Wr) :
    Serial d M ⟨[xs.map fun (l,x) => .acc ⟨l,.write sem (x % 2 ^ (8 * k))⟩],[]⟩ := by
  induction xs generalizing M with
  | nil => trivial
  | cons x xs ih => exact ⟨okWrite rfl rfl,ih⟩

theorem load (geo : Layout.Facts ℓ d) (hm : M.Ok) {s z : TState Reg} {sp k ds a cs ev r}
    (h : loadStep (ℓ.env d c t) s sp k ds a cs ev = some (r,z))
    (readEv : ∀ ls v, Mem.Read d M ls v → ∃ e, ownStep (ev ls v) = some e ∧ e.Ok d M ∧ e.wv = none) :
    ∃ cs', Accepted d M s (loadStep (ℓ.env d c t) s sp k ds a cs' ev) := by
  simp only [loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,ha,ls,he,_⟩ := h
  obtain ⟨hl,hd⟩ := geo.elems he
  obtain ⟨cs',hc,hload,hread⟩ := series (xs := ls)
    (P := fun fp (y : Val × Nat) => Mem.Read d M fp y.1)
    (Q := fun y => Loaded k y.1 y.2) (fun fp hp => by
      obtain ⟨v,hv⟩ := read (d := d) hm (hd _ hp).2.2
      obtain ⟨x,hx⟩ := Loaded.exists k v
      exact ⟨⟨v,x⟩,hv,hx⟩)
  have gg : cs'.length = ds.length ∧ ∀ y ∈ cs', Loaded k y.1 y.2 := ⟨hc.trans hl,hload⟩
  have hg := (Option.guard_eq_some' (p := cs'.length = ds.length ∧
    ∀ y ∈ cs', Loaded k y.1 y.2) ()).mpr gg
  have clocks := registerClocks Prod.fst (fun x => x.2.2) (ds.zip cs') s
  refine ⟨cs',?_⟩
  simp only [loadStep,ha,he,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨?_,clocks.1,clocks.2,?_⟩
  · apply reads
    intro e he
    simp only [steps,List.flatMap_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil] at he
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e',he',hok⟩ := readEv _ _ (hread p hp)
    obtain rfl := Option.some.inj (h.symm.trans he')
    exact hok
  · intro n hn
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    obtain ⟨p,hp,hx⟩ := List.mem_map.mp hn
    obtain ⟨_,he,_⟩ := readEv _ _ (hread p hp)
    rw [hx] at he
    cases he

theorem reduction (hm : M.Ok) (k : Nat) (sem : Strength (Rd × Wr))
    {xs : List (List Loc × AtomUpd)} {w}
    (h : ∀ p ∈ xs, p.1.Nodup ∧ ∀ l ∈ p.1, Layout.Data w l) :
    ∃ us : List Val, us.length = xs.length ∧
      Serial d M ⟨[(xs.zip us).map fun ((l,x),u) => .acc ⟨l,.rmw sem (.atom x k) none u⟩],[]⟩ := by
  induction xs generalizing M with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons p xs ih =>
    obtain ⟨nd,hw⟩ := h p (by simp)
    obtain ⟨v,hv⟩ := read (d := d) hm hw
    obtain ⟨us,hlen,hs⟩ := ih (hm.put nd (((Upd.atom p.2 k).eval v).getD v))
      (fun x hx => h x (by simp [hx]))
    exact ⟨v::us,by simp [hlen],okRead hv rfl rfl,hs⟩

theorem product (hp : d.paired = false) (hm : M.Ok) {s : TState Reg} {k dst o a aT b i ms en}
    {x f rs ds} (hx : (ℓ.env d c t).mmaOf s k dst o a aT b i ms en = some x)
    (ok : x.ok) (hf : x.arith (ℓ.env d c t).arch = some f)
    (hr : (ℓ.env d c t).mmaReads x = some rs)
    (hd : (ℓ.env d c t).mmaCells x = some ds) :
    ∃ choice, Accepted d M s
      (Instr.step (ℓ.env d c t) s (.mma k dst o a aT b i ms en) choice) := by
  obtain ⟨vs,hv,_,hread⟩ := series (xs := rs)
    (P := fun p v => Mem.Read d M p.1 v) (Q := fun _ => True) (fun p hp => by
      obtain ⟨w,hw⟩ := Layout.mmaReads hr _ hp
      obtain ⟨v,hv⟩ := read (d := d) hm hw
      exact ⟨v,hv,trivial⟩)
  obtain ⟨ws,hws,hresult⟩ := words hf vs
  refine ⟨[(vs,ws)],?_⟩
  rw [mmaStep_some (ℓ.pair_none d hp c t) hx ok hf hr hd hv hws hresult, Accepted]
  refine ⟨?_,rfl,rfl,by simp⟩
  let inputs : List (Access Loc Nat .unit) :=
    (rs.zip vs).map fun ((fp,op),v) => ⟨fp,.read .weak (.feed op) v⟩
  have sorted : ∀ a ∈ inputs, Real.tier a = 0 := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  let output : List (Access Loc Nat .unit) :=
    if ds.isEmpty then [] else [⟨ds,.write .weak (ws.foldr (fun w n => w + 2 ^ 32 * n) 0)⟩]
  have sorted' : ∀ a ∈ output, Real.tier a = 2 := by
    unfold output
    split <;> simp [Real.tier]
  have good (rd : Nat → Val) : Scan d M (inputs.map (effect rd)) := by
    apply reads
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨okRead (hread p hp) rfl rfl,rfl⟩
  change Scan d M (unitSteps (inputs ++ output) ++ [] ++ [])
  rw [List.append_nil,List.append_nil,grouped sorted sorted' (.inr rfl),List.map_append]
  apply (good _).append
  unfold output
  split
  · trivial
  · exact ⟨okWrite rfl rfl,trivial⟩

end Lachesis.Realizable.Single
