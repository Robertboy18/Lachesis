import Proofs.Kit.Realizable.Front.LayoutArrays
import Proofs.Kit.Realizable.Serial

/-!
# Poll attempts and memory

During a batch of failed first attempts, a CAS can replace bytes by
an object from another byte of its footprint. A numeric comparison
can still answer only if all its bytes were numbers or leftovers to
begin with, and then the tested bits have not changed. An answering
object in an mbarrier query came from within the same eight bytes by
alignment. Both facts compose over the batch.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

namespace Poll

variable {ℓ : KLaunch} {d : KDecoded} {M N P : Mem} {fp : List Loc} {v : Val}

/-- Use one fixed choice per numeric slice, but permit any object
among the sources, for example one that answers a parity query. -/
def Choice (M : Mem) (fp : List Loc) (v : Val) : Prop :=
  (∃ l ∈ fp, (M l).2.obj ∧ v = (M l).2) ∨
  (¬∃ l ∈ fp, (M l).2.obj) ∧
    ∃ n, v = .num n ∧ ∀ i l, fp[i]? = some l → M.digit 8 l = bits n (8 * i) 8

theorem pick (hM : M.Ok) (bytes : ∀ l ∈ fp, Byte l) (d : KDecoded) :
    ∃ v, Mem.Read d M fp v ∧ Choice M fp v := by
  by_cases h : ∃ l ∈ fp, (M l).2.obj
  · obtain ⟨l,hl,ho⟩ := h
    exact ⟨_,Mem.read_obj hl ho,.inl ⟨l,hl,ho,rfl⟩⟩
  obtain ⟨n,hn,hbits⟩ := Mem.pick_num hM (fun l hl => (bytes l hl).width d) h
  exact ⟨_,hn,.inr ⟨h,n,rfl,hbits⟩⟩

/-- The two ways in which a first attempt can affect later polls. -/
structure Keeps (ℓ : KLaunch) (d : KDecoded) (M N : Mem) : Prop where
  other : ∀ l, ¬Byte l → N l = M l
  digits : ∀ l, (N l).2.obj = false → (M l).2.obj = false ∧ M.digit 8 l = N.digit 8 l
  objects : ∀ {c t n ls}, (ℓ.env d c t).bytes (.sp .shared) 8 8 n = some ls →
    ∀ l ∈ ls, (N l).2.obj → ∃ m ∈ ls, (N l).2 = (M m).2

theorem Keeps.refl : Keeps ℓ d M M :=
  ⟨fun _ _ => rfl,fun _ h => ⟨h,rfl⟩,fun _ l hl _ => ⟨l,hl,rfl⟩⟩

theorem Keeps.trans (h₁ : Keeps ℓ d M N) (h₂ : Keeps ℓ d N P) : Keeps ℓ d M P := by
  refine ⟨fun l h => (h₂.other l h).trans (h₁.other l h),?_,?_⟩
  · intro l h
    obtain ⟨hn,hp⟩ := h₂.digits l h
    obtain ⟨hm,he⟩ := h₁.digits l hn
    exact ⟨hm,he.trans hp⟩
  · intro c t n ls hb l hl ho
    obtain ⟨m,hm,he⟩ := h₂.objects hb l hl ho
    obtain ⟨y,hy,hy'⟩ := h₁.objects hb m hm (he ▸ ho)
    exact ⟨y,hy,he.trans hy'⟩

/-- First-attempt CAS write. Its update defaults to its input on objects. -/
theorem keeps_put (geo : Layout.Facts ℓ d) {c t w k a}
    (hb : (ℓ.env d c t).bytes w k k a = some fp)
    (hw : w ≠ .sp .tmem) (hk : k = 4 ∨ k = 8)
    {b x : Nat} {e : Cond} (still : b = x ∨ e.eval (.num b) = some true)
    (hv : Choice M fp v) :
    Keeps ℓ d M (M.put fp (((Upd.cas b x k e).eval v).getD v)) := by
  obtain ⟨nd,len,bytes⟩ := geo.bytes hb
  have other (l) (hl : ¬ Byte l) : l ∉ fp := fun hf => hl ((bytes l hf).byte hw)
  refine ⟨fun l hn => by rw [Mem.put,ite_eq_right (other l hn)],?_,?_⟩
  · intro l hn
    by_cases hl : l ∈ fp
    · rw [Mem.put,ite_eq_left hl] at hn
      rcases hv with ⟨m,hm,ho,rfl⟩ | ⟨no,n,rfl,hbits⟩
      · cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at ho hn
      rw [retry still,Option.getD_some]
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨Bool.eq_false_iff.mpr (fun h => no ⟨_,hl,h⟩),?_⟩
      rw [hbits i l hi,Mem.digit_num (n := n % 2 ^ (8 * k)) 8 nd (by rw [Mem.put,ite_eq_left hl]) hi]
      exact (bits_mod n (8 * k) (8 * i) 8 (by omega)).symm
    · simp only [Mem.digit,Mem.put,ite_eq_right hl] at hn ⊢
      exact ⟨hn,trivial⟩
  · intro c' t' n ls hq l hl ho
    by_cases hi : l ∈ fp
    · rw [Mem.put,ite_eq_left hi] at ho ⊢
      rcases hv with ⟨m,hm,hmo,rfl⟩ | ⟨_,y,rfl,_⟩
      · refine ⟨m,geo.inside hq hb hk l hl hi m hm,?_⟩
        cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at hmo ⊢
      rw [retry still,Option.getD_some] at ho
      cases ho
    · exact ⟨l,hl,by rw [Mem.put,ite_eq_right hi]⟩

/-- The two sorts of exit tests the front end puts in a loop. -/
def Test (ℓ : KLaunch) (d : KDecoded) (fp : List Loc) (e : Cond) : Prop :=
  (∃ c sg n rep, e = .cmp c (8 * fp.length) sg n rep) ∨
  (∃ p c t n, e = .parity p ∧ (ℓ.env d c t).bytes (.sp .shared) 8 8 n = some fp)

def Ready (d : KDecoded) (M : Mem) (fp : List Loc) (e : Cond) : Prop :=
  ∃ v, Mem.Read d M fp v ∧ Choice M fp v ∧ e.eval v = some true

private theorem low {x y : Nat} (same : ∀ i l, fp[i]? = some l →
    bits x (8 * i) 8 = bits y (8 * i) 8) :
    x % 2 ^ (8 * fp.length) = y % 2 ^ (8 * fp.length) := by
  have bd (v : Nat) : v % 2 ^ (8 * fp.length) < 256 ^ fp.length := by
    rw [pow_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  apply Real.eq_of_bytes (bd x) (bd y)
  intro i hi
  have cut (v : Nat) : v % 2 ^ (8 * fp.length) / 256 ^ i % 256 = bits v (8 * i) 8 := by
    simpa only [bits,pow_mul,Nat.reducePow] using bits_mod v (8 * fp.length) (8 * i) 8 (by omega)
  rw [cut x,cut y,same i _ (List.getElem?_eq_getElem hi)]

theorem Keeps.back (h : Keeps ℓ d M N) (ok : M.Ok) (bytes : ∀ l ∈ fp, Byte l)
    {e : Cond} (test : Test ℓ d fp e) (r : Ready d N fp e) : Ready d M fp e := by
  obtain ⟨v,_,hv,yes⟩ := r
  rcases test with ⟨c,sg,n,rep,rfl⟩ | ⟨p,c,t,n,rfl,hb⟩
  · rcases hv with ⟨l,_,ho,rfl⟩ | ⟨no,y,rfl,hy⟩
    · cases he : (N l).2 <;> simp [he,Val.obj,Cond.eval] at ho yes
    have plain (l) (hl : l ∈ fp) :=
      h.digits l (Bool.eq_false_iff.mpr fun ho => no ⟨_,hl,ho⟩)
    have none : ¬∃ l ∈ fp, (M l).2.obj := by
      rintro ⟨l,hl,ho⟩
      rw [(plain l hl).1] at ho
      cases ho
    obtain ⟨x,hx,hbits⟩ := Mem.pick_num ok (fun l hl => (bytes l hl).width d) none
    have he := low (fp := fp) (x := x) (y := y) (fun i l hi =>
      (hbits i l hi).symm.trans ((plain l (List.mem_of_getElem? hi)).2.trans (hy i l hi)))
    exact ⟨_,hx,.inr ⟨none,x,rfl,hbits⟩,by simpa only [Cond.eval,Cmp.on,toInt,he] using yes⟩
  · rcases hv with ⟨l,hl,ho,rfl⟩ | ⟨_,_,rfl,_⟩
    · obtain ⟨m,hm,he⟩ := h.objects hb l hl ho
      have hm' : (M m).2.obj := he ▸ ho
      exact ⟨_,Mem.read_obj hm hm',.inl ⟨m,hm,hm',rfl⟩,he ▸ yes⟩
    · cases yes

end Poll

/-! ## Returning or making the first attempt

A poll can take both stages immediately on an answering value. If
there is none, it can still issue the first access at the current
point in a batch. The blocked access consults the memory at the end
of the batch. -/

variable {ℓ : KLaunch} {d : KDecoded}

def PollAt (env : Env Reg Loc) (s : TState Reg) : Prop :=
  ∃ g i, env.code[s.pc]? = some (g,i) ∧ g.eval env s = some true ∧
    i.mask = none ∧ independent i = false ∧ ∃ r z, Valid env s r z

structure Polled (env : Env Reg Loc) (s : TState Reg) (r : StepOut Loc) (z : TState Reg) : Prop where
  valid : Valid env s r z
  meets : z.meets = s.meets
  clu : z.clu = s.clu
  units : r.unit = []
  own : ∀ x ∈ r.own.flatten, ∃ a, x = .acc a ∧ ∀ l ∈ a.fp, Byte l

namespace Poll

variable {M N : Mem} {env : Env Reg Loc} {s : TState Reg} {fp : List Loc} {e : Cond}

/-- The initial memory decides which polls can return. First attempts
are scanned from the evolving memory, and stalls checked on the final one. -/
def Action (ℓ : KLaunch) (d : KDecoded) (env : Env Reg Loc) (s : TState Reg) (M N : Mem) : Prop :=
  (∃ r z, Polled env s r z ∧ Serial d M r) ∨
  ∃ r z, Polled env s r z ∧
    let es := beforeStage r 1
    let O := es.foldl Effect.advance N
    Scan d N es ∧ O.Ok ∧ Keeps ℓ d N O ∧
      ∀ F, F.Ok → Keeps ℓ d M F → Stalled d F r 1

private theorem stuck (base : M.Ok) (bytes : ∀ l ∈ fp, Byte l)
    (test : Test ℓ d fp e) (no : ¬ Ready d M fp e)
    (ok : N.Ok) (pres : Keeps ℓ d M N) :
    ∃ v, Mem.Read d N fp v ∧ (e.eval v == some true) = false := by
  obtain ⟨v,hv,h⟩ := pick ok bytes d
  exact ⟨v,hv,Bool.eq_false_iff.mpr (fun yes => no (pres.back base bytes test
    ⟨_,hv,h,beq_iff_eq.mp yes⟩))⟩

private theorem read_ok {a : Access Loc Empty .thread} {v}
    (rv : a.op.rv? = some v) (h : Mem.Read d M a.fp v) (w : a.op.blocks → a.op.answers) :
    (effect Empty.elim a).Ok d M :=
  ⟨fun _ he => Option.some.inj (rv.symm.trans he) ▸ h,w⟩

theorem reads {a b : Strength Rd} {use : Use .thread}
    (base : M.Ok) (now : N.Ok) (ne : fp ≠ []) (bytes : ∀ l ∈ fp, Byte l)
    (test : Test ℓ d fp e) (plain : ∀ v, (Op.read (R := Empty) a use v).blocks = false)
    (make : ∀ u w, ∃ z, Polled env s
      ⟨[[.acc ⟨fp,.read a use u⟩],[.acc ⟨fp,.read b (.wait e) w⟩]],[]⟩ z) :
    Action ℓ d env s M N := by
  by_cases yes : Ready d M fp e
  · obtain ⟨v,hv,_,hy⟩ := yes
    obtain ⟨z,hz⟩ := make v v
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok d M ∧
      (effect Empty.elim (p := .thread) ⟨fp,.read b (.wait e) v⟩).Ok d M ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp), read_ok rfl hv (fun _ => beq_iff_eq.mpr hy),trivial⟩
  obtain ⟨v,hv,_⟩ := pick now bytes d
  obtain ⟨z,hz⟩ := make v v
  right
  refine ⟨_,_,hz,?_,now,Keeps.refl,?_⟩
  · change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok d N ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp),trivial⟩
  · intro F ok keep
    obtain ⟨x,hx,no⟩ := stuck base bytes test yes ok keep
    exact ⟨⟨fp,.read b (.wait e) v⟩,x,rfl,rfl,ne,hx,no⟩

theorem cas {sem : Strength (Rd × Wr)} {b x k n : Nat} {t : Cmp} {sg rep : Bool}
    (base : M.Ok) (now : N.Ok) (geo : Layout.Facts ℓ d)
    {c u w a} (hb : (ℓ.env d c u).bytes w k k a = some fp)
    (hw : w ≠ .sp .tmem) (hk : k = 4 ∨ k = 8)
    (still : b = x ∨ (Cond.cmp t (8*k) sg n rep).eval (.num b) = some true)
    (make : ∀ v y, ∃ z, Polled env s
      ⟨[[.acc ⟨fp,.rmw sem (.cas b x k (.cmp t (8*k) sg n rep)) (some .ret) v⟩],
        [.acc ⟨fp,.rmw sem (.atom (.cas b x) k) (some (.wait (.cmp t (8*k) sg n rep))) y⟩]],[]⟩ z) :
    Action ℓ d env s M N := by
  let cond := Cond.cmp t (8*k) sg n rep
  let first (v) : Access Loc Empty .thread := ⟨fp,.rmw sem (.cas b x k cond) (some .ret) v⟩
  let last (v) : Access Loc Empty .thread := ⟨fp,.rmw sem (.atom (.cas b x) k) (some (.wait cond)) v⟩
  obtain ⟨nd,len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte l := (data l hl).byte hw
  have ne : fp ≠ [] := by intro he; simp [he] at len; omega
  have test : Test ℓ d fp cond := .inl ⟨t,sg,n,rep,by rw [len]⟩
  by_cases yes : Ready d M fp cond
  · obtain ⟨v,hv,_,hy⟩ := yes
    obtain ⟨y,rfl⟩ : ∃ y, v = .num y := by cases v <;> simp [cond,Cond.eval] at hy ⊢
    let q := y % 2 ^ (8*k)
    obtain ⟨z,hz⟩ := make (.num y) (.num q)
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (first (.num y))).Ok d M ∧
      (effect Empty.elim (last (.num q))).Ok d
        (M.put fp (((Upd.cas b x k cond).eval (.num y)).getD (.num y))) ∧ True
    have upd := retry (x := y) (k := k) still
    change (Upd.cas b x k cond).eval (.num y) = some (.num q) at upd
    rw [upd,Option.getD_some]
    have hbnd : q < 2 ^ (fp.map fun l => (d.V.spaceOf l).bits).sum := by
      rw [width_sum (fun l hl => (bytes l hl).width d), len]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr : Mem.Read d (M.put fp (.num q)) fp (.num q) :=
      Mem.read_num ne nd hbnd (fun _ h => by rw [Mem.put,ite_eq_left h])
    refine ⟨read_ok rfl hv (by intro h; cases h),read_ok rfl hr (fun _ => ?_),trivial⟩
    change (cond.eval (.num q) == some true) = true
    apply beq_iff_eq.mpr
    simpa only [cond,q,Cond.eval,Cmp.on,toInt,Nat.mod_mod] using hy
  obtain ⟨v,hv,hc⟩ := pick now bytes d
  obtain ⟨z,hz⟩ := make v v
  right
  refine ⟨_,_,hz,?_,now.put nd _,keeps_put geo hb hw hk still hc,?_⟩
  · change (effect Empty.elim (first v)).Ok d N ∧ True
    exact ⟨read_ok rfl hv (by intro h; cases h),trivial⟩
  · intro F ok keep
    obtain ⟨y,hy,no⟩ := stuck base bytes test yes ok keep
    exact ⟨last v,y,rfl,rfl,ne,hy,no⟩

end Poll

end Lachesis.Realizable
