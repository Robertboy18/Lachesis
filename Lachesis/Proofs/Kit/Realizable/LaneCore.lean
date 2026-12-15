import Proofs.Kit.Realizable.SingleLine

/-!
# A lane at a warp instruction

A lane can issue its Tensor Memory work before it meets. The instance
and the read answers of the common stages come from the schedule. After
the warp has arrived, most tails can be run without further waiting.
CTA arrivals, cluster waits and grants share words with other participants.
-/

namespace Lachesis.Realizable.Lane

open Front

inductive Duty
  | immediate
  | cta (b : Fin 16) (k : Nat) (wait : Bool)
  | cluster
  | grant (k : Nat)
  deriving DecidableEq

def duty (env : Env Reg Loc) (s : TState Reg) (x : Nat) : Instr Reg → Duty
  | .bar _ n w => .cta ⟨x % 16,Nat.mod_lt _ (by decide)⟩ (((s.val env n).getD 0) % 2^32) w
  | .cluWait => .cluster
  | .alloc .. => .grant ((nUnits x).getD 0)
  | _ => .immediate

def tick : Instr Reg → Nat
  | .cluWait | .cluArrive _ => 1
  | _ => 0

def check (env : Env Reg Loc) (x : Nat) (ins : Offers) : Instr Reg → Bool
  | .bar .. | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .tcSt .. => ArgOk x ins
  | .ldmatrix _ ds _ => env.matrixOk ds.length ins
  | .stmatrix _ _ xs => env.matrixOk xs.length ins
  | _ => true

def legal (env : Env Reg Loc) (s : TState Reg) (x : Nat) : Instr Reg → Prop
  | .bar _ n w => ∃ a, s.val env n = some a ∧ (env.barCount (a % 2^32) w).isSome
  | .alloc .. => (nUnits x).isSome
  | _ => True

def rows (ys : List (List (Ev Loc))) := ys.map (·.filterMap ownStep)

structure Made (env : Env Reg Loc) (s : TState Reg) (x : Nat) (ins : Offers)
    (pre : List (List Effect)) (ys : List (List (Ev Loc))) (r : StepOut Loc) (z : TState Reg) : Prop where
  valid : Valid env s r z
  meets : ∀ l o y, Ev.meet l o y ∈ r.own.flatten ↔
    l = env.meet s.meets ∧ o = ⟨s.pc,x⟩ ∧ y = ins
  failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = 0
  stages_eq : stages r = pre ++ rows ys
  own_drop : r.own.drop pre.length = ys

def Accept (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg) (x : Nat) (ins : Offers)
    (pre : List (List Effect)) (ord : Bool) (a w : Val) (tail : List (List (Ev Loc))) : Prop :=
  ∃ r z, Made env s x ins pre (syncEvs env s x ord (ins,a,w) ++ tail) r z ∧
    ((z.fault ∧ z.pc = s.pc) ∨ (z.meets = s.meets + 1 ∧ z.clu = s.clu + tick i))

def Tail (d : KDecoded) (env : Env Reg Loc) (s : TState Reg)
    (accept : List (List (Ev Loc)) → Prop) : Duty → Prop
  | .immediate =>
    ∀ N : Mem, N.Ok → ∃ ys, accept ys ∧ Scan d N (rows ys).flatten ∧
      let L := ((rows ys).flatten.foldl Effect.advance N)
      L.Ok ∧ ∀ c b, L (.bar c b) = N (.bar c b)
  | .cta b k wait =>
    ∀ u v, accept (barEvs (env.bar b) k (Batch.target env.ctaSize k) (weight env) wait u v)
  | .cluster =>
    ∀ v, accept [[.acc ⟨[env.round (s.clu / 2)], .read (.strong .acquire .cluster)
      (.wait (.reached env.cluSize)) v⟩]]
  | .grant k =>
    let l := env.meet s.meets
    let last := fun w' => [[Ev.acc ⟨[l], .read .weak (.wait (.reached (env.peers + 1))) w'⟩]]
    if env.leads then
      ∃ la ld, env.alloc = some la ∧ (∀ l ∈ ld, Byte l) ∧
      (∃ b cs, env.span (32 * b) 128 (32 * k) = some cs) ∧
      ∀ v b cs u w w', Val.fits v b k → env.span (32 * b) 128 (32 * k) = some cs →
        accept ([[.acc ⟨[la], .rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩],
          [.acc ⟨cs, .rmw .weak (.alloc b k) none u⟩], [.acc ⟨ld, .write .weak (32 * b)⟩],
          [.acc ⟨[l], .rmw .weak .rendezvousArrive none w⟩]] ++ last w')
    else ∀ w', accept (last w')

def Prepared (d : KDecoded) (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg) (x : Nat)
    (ins : Offers) (M : Mem) : Prop :=
  ∃ pre : List (List Effect), Scan d M pre.flatten ∧
    (pre.flatten.foldl Effect.advance M).Ok ∧
    (∀ l, ¬Cell l → pre.flatten.foldl Effect.advance M l = M l) ∧
    if MeetOk s ins && check env x ins i then
      ∃ ord, ∀ a w, Tail d env s (Accept env s i x ins pre ord a w) (duty env s x i)
    else
      ∃ r z, Made env s x ins pre [[meetEv env s x ins]] r z ∧ z.fault ∧ z.pc = s.pc

variable {d : KDecoded} {env : Env Reg Loc} {i : Instr Reg} {s : TState Reg}
  {x : Nat} {ins : Offers} {ord : Bool} {a w : Val} {ys : List (List (Ev Loc))} {M : Mem}

/-- Even where the meeting fails its checks, the choice must pass the
operand guards. Such a choice exists for every tail. -/
theorem Tail.some {P : List (List (Ev Loc)) → Prop} {j : Duty}
    (hm : M.Ok) (h : Tail d env s P j) : ∃ ys, P ys := by
  cases j with
  | immediate =>
    obtain ⟨ys,hy,_⟩ := h M hm
    exact ⟨ys,hy⟩
  | cta => exact ⟨_,h .leftover .leftover⟩
  | cluster => exact ⟨_,h .leftover⟩
  | grant =>
    simp only [Tail] at h
    split at h
    · obtain ⟨_,_,_,_,⟨b,cs,hb⟩,make⟩ := h
      exact ⟨_,make .leftover b cs .leftover .leftover .leftover rfl hb⟩
    · exact ⟨_,h .leftover⟩

/-- The outcome of a rendezvous with no issue of its own. -/
def Response (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg) (x : Nat)
    (ins : Offers) (ord : Bool) (a w : Val) (ys : List (List (Ev Loc))) : Prop :=
  if MeetOk s ins && check env x ins i then
    Accept env s i x ins [] ord a w ys
  else
    ∃ r z, Made env s x ins [] [[meetEv env s x ins]] r z ∧ z.fault ∧ z.pc = s.pc

theorem posted (hm : M.Ok) (ord : Bool)
    (h : ∀ a w, Tail d env s (Response env s i x ins ord a w) (duty env s x i)) :
    Prepared d env s i x ins M := by
  refine ⟨[],trivial,hm,fun _ _ => rfl,?_⟩
  unfold Response at h
  split
  · rename_i yes
    simp only [yes,ite_true] at h
    exact ⟨ord,h⟩
  · rename_i no
    simp only [no] at h
    exact ((h .leftover .leftover).some hm).choose_spec

/-- Active line and membership-mask guards are independent of the
meeting itself and of the memory answers. -/
def Live (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg) : Prop :=
  ∀ (q : Choice i) {r z}, Instr.step env s i q = some (r,z) → Valid env s r z

def Mask (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg) : Prop :=
  ∃ m n, i.mask = some m ∧ s.val env m = some n ∧ n % 2 ^ 32 = full

theorem mask_of_meet {mt : Meet} {s' ok r z}
    (h : meetStep env s i x ord mt ys s' ok = some (r,z)) : Mask env s i := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨m,hm,n,hn,_,hf,_⟩ := h
  exact ⟨m,n,hm,hn,hf⟩

theorem fullMask (h : i.mask = some (.imm full)) : Mask env s i :=
  ⟨_,full,h,rfl,by decide⟩

def Quiet (ys : List (List (Ev Loc))) : Prop :=
  (∀ l o y, Ev.meet l o y ∉ ys.flatten) ∧
  (∀ n, Ev.issue (.tryCancel n) ∉ ys.flatten)

theorem reply (line : Live env s i) (mask : Mask env s i)
    (q : Choice i) {s' : Option (TState Reg)}
    (eq : Instr.step env s i q = meetStep env s i x ord (ins,a,w) ys s' (check env x ins i))
    (quiet : Quiet ys) (time : ∀ z, s' = some z → z.meets = s.meets ∧ z.clu = s.clu + tick i) :
    Response env s i x ins ord a w ys := by
  obtain ⟨m,n,hm,hn,hf⟩ := mask
  simp only [meetStep,hm,hn,hf,Option.bind_eq_bind,Option.bind_some,guard_true,Option.pure_def] at eq
  unfold Response
  split
  · rename_i yes
    rw [ite_eq_left yes] at eq
    refine ⟨_,_,⟨line q eq,?_,?_,rfl,rfl⟩,?_⟩
    · intro l o y
      simp [syncEvs,meetEv,quiet.1]
    · intro n
      simp [syncEvs,meetEv,quiet.2]
    · cases s' with
      | none => exact .inl ⟨rfl,rfl⟩
      | some z =>
        obtain ⟨hc,ht⟩ := time z rfl
        exact .inr ⟨congrArg (· + 1) hc,ht⟩
  · rename_i no
    rw [ite_eq_right no] at eq
    refine ⟨_,_,⟨line q eq,?_,?_,rfl,rfl⟩,rfl,rfl⟩
    · simp [meetEv]
    · simp [meetEv]

theorem instant {P : List (List (Ev Loc)) → Prop} (h : P []) :
    Tail d env s P .immediate := by
  exact fun _ hm => ⟨[],h,trivial,hm,fun _ _ => rfl⟩

/-! ## Local effects at a meeting

A lane may issue reads and writes of cells before it meets, or process
an immediate tail after it meets. The two scans protect different parts
of the memory. -/

variable {es : List Effect}

theorem keeps (hm : M.Ok) (P : Loc → Prop)
    (h : ∀ e ∈ es, e.wv ≠ none → e.fp.Nodup ∧ ∀ l ∈ e.fp, ¬ P l) :
    (es.foldl Effect.advance M).Ok ∧ ∀ l, P l → es.foldl Effect.advance M l = M l := by
  induction es generalizing M with
  | nil => exact ⟨hm,fun _ _ => rfl⟩
  | cons e es ih =>
    rw [List.foldl_cons,Effect.advance]
    have rest := fun e' he' => h e' (List.mem_cons_of_mem e he')
    cases he : e.wv with
    | none => exact ih hm rest
    | some v =>
      obtain ⟨nd,hp⟩ := h e (by simp) (by simp [he])
      obtain ⟨ok,heq⟩ := ih (hm.put nd v) rest
      refine ⟨ok,fun l hl => (heq l hl).trans ?_⟩
      simp [Mem.put,show l ∉ e.fp from fun h' => hp _ h' hl]

theorem one (d : KDecoded) (hm : M.Ok) (l : Loc) : ∃ v, Mem.Read d M [l] v :=
  Mem.read_exists (k := (d.V.spaceOf l).bits) hm (by simp)

theorem update (P : List (List (Ev Loc)) → Prop) (l : Loc) (sem : Strength (Rd × Wr))
    (u : Upd) (no : ∀ c b, l ≠ .bar c b)
    (use : ∀ v, P [[.acc ⟨[l],.rmw sem u none v⟩]]) : Tail d env s P .immediate := by
  intro N hn
  obtain ⟨v,hv⟩ := one d hn l
  refine ⟨_,use v,⟨Single.okRead hv rfl rfl,trivial⟩,hn.put (fp := [l]) (by simp) ((u.eval v).getD v),?_⟩
  intro c b
  change N.put [l] _ (.bar c b) = _
  simp [Mem.put,Ne.symm (no c b)]

theorem elements (hm : M.Ok) (k : Nat) {A : Type} {xs : List A}
    (fp : A → List Loc) {w : Win} (data : ∀ x ∈ xs, ∀ l ∈ fp x, Layout.Data w l) :
    ∃ ys : List (Val × Nat), ys.length = xs.length ∧ (∀ y ∈ ys, Loaded k y.1 y.2) ∧
      ∀ p ∈ xs.zip ys, Mem.Read d M (fp p.1) p.2.1 := by
  apply Single.series (xs := xs) (P := fun x (y : Val × Nat) => Mem.Read d M (fp x) y.1)
    (Q := fun y => Loaded k y.1 y.2)
  intro x hx
  obtain ⟨v,hv⟩ := Single.read (d := d) hm (data x hx)
  obtain ⟨n,hn⟩ := Loaded.exists k v
  exact ⟨(v,n),hv,hn⟩

theorem writeList {R : Type} {p : Perf} {bs : List (Access Loc R p)} (src : R → Val)
    (h : ∀ a ∈ bs, a.op.rv? = none ∧ a.op.blocks = false) :
    Scan d M (bs.map (effect src)) := by
  induction bs generalizing M with
  | nil => trivial
  | cons a bs ih =>
    obtain ⟨rd,nb⟩ := h a (by simp)
    exact ⟨Single.okWrite rd nb,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

end Lachesis.Realizable.Lane
