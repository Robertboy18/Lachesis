import Proofs.SealKV.Contract
import Proofs.Kit.Input

/-!
The captured module declares other global symbols. Launch allocations
are disjoint from their bytes. The merge's reads and writes use only
parameter bytes and allocated global buffers.
-/

namespace Lachesis.SealKV

open Front

variable {ℓ : KLaunch} {d : KDecoded}

private theorem located_var {V : Vars} {c t k n : Nat} {sp : Space} {l : Loc}
    (h : V.locate c t sp k n = some l) :
    ∃ v ∈ V.vars, v.space = sp ∧ v.base ≤ n ∧ n < v.base + v.size ∧
      l = .byte v.name (match sp with
        | .local => some (c, some t) | .shared => some (c, none) | _ => none) (n-v.base) := by
  unfold Vars.locate at h
  obtain ⟨v, hm, hv⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hm, hsp⟩ := List.mem_filter.mp hm
  have he : v.space = sp := by simpa using hsp
  split_ifs at hv with hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨v,hm,he,hd.1.1.1,hd.1.1.2,by cases sp <;> simpa [he] using hv.symm⟩

private theorem global_exists_one {V : Vars} {c t k n : Nat} {l : Loc}
    (h : V.locate c t .global k n = some l) :
    (V.locate c t .global 1 n).isSome := by
  obtain ⟨v,hm,hsp,h1,h2,_⟩ := located_var h
  have hmem : v ∈ V.vars.filter (·.space == .global) := by simp [hm,hsp]
  unfold Vars.locate
  rw [List.findSome?_isSome_iff]
  exact ⟨v,hmem,by simp [h1,h2,hsp,Nat.mod_one]⟩

private theorem vars_global_same {v : Var} {n : Nat} (hv : v ∈ (d.vars n).vars) (hs : v.space = .global) :
    v ∈ d.V.vars := by
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hv
  split at he
  · rename_i hc
    have hs' := congrArg Var.space he
    change u.space = v.space at hs'
    have : u.space = v.space := hs'
    rw [hc.1, hs] at this
    contradiction
  · exact he ▸ hu

theorem global_at_buffer (ha : ℓ.Admits d) (hg : GlobalsBelow d)
    {c t k n : Nat} {A : Alloc} (hA : A ∈ ℓ.allocs) (h1 : A.base ≤ n) (h2 : n < A.base + A.size) :
    (ℓ.env d c t).locate (.sp .global) k n = ℓ.allocLoc k n := by
  have hg' : (d.vars ℓ.dyn).locate c t .global k n = none := by
    cases hloc : (d.vars ℓ.dyn).locate c t .global k n with
    | none => rfl
    | some l =>
      obtain ⟨v, hv, hs, _, hn, _⟩ := located_var hloc
      have hlo : n < sharedGeneric := hn.trans_le (hg v (vars_global_same hv hs) hs)
      have hlocal : n < localGeneric := hlo.trans_le (by decide)
      have hnone := ha.2.2.2.2.2.2.1 A hA c t n h1 h2
      have hnone' : (d.vars ℓ.dyn).locate c t .global 1 n = none := by
        simpa [Vars.locateIn_generic, Nat.not_le_of_lt hlo, Nat.not_le_of_lt hlocal] using hnone
      have hhit := global_exists_one hloc
      simp [hnone'] at hhit
  simp [KLaunch.env, threadEnv, KLaunch.locate, Vars.locateIn, hg']

/-- An aligned vector in an allocated buffer has exactly the allocation's bytes. -/
theorem elems_buffer (ha : ℓ.Admits d) (hg : GlobalsBelow d)
    {c t k m n : Nat} (hk : 0 < k*m) (hb : ℓ.Buffer n (k*m)) (hal : n % (k*m) = 0) :
    ∃ fps, (ℓ.env d c t).elems (.sp .global) k m n = some fps ∧
      ∀ i < m, ∃ fp, fps[i]? = some fp ∧ fp.length = k ∧
        ∀ j l, fp[j]? = some l → ℓ.allocLoc 1 (n + i*k + j) = some l := by
  obtain ⟨A,hA,h1,h2⟩ := hb
  obtain ⟨a,haA⟩ := List.mem_iff_getElem?.mp hA
  have hdis : ∀ i A', ℓ.allocs[i]? = some A' → i ≠ a → A'.base + A'.size ≤ A.base ∨ A.base + A.size ≤ A'.base :=
    fun i A' hi hne => ha.2.2.2.2.2.1 i a A' A hi haA hne
  have hloc : ∀ j < k*m, ∀ al, (ℓ.env d c t).locate (.sp .global) al (n+j) = ℓ.allocLoc al (n+j) :=
    fun j hj al => global_at_buffer ha hg hA (by omega) (by omega)
  have hbase := allocLoc_eq ℓ haA h1 h2 hal hk hdis
  have ht : (ℓ.env d c t).locate (.sp .global) (k*m) n = some (.heap a (n-A.base)) := by
    rw [← Nat.add_zero n, hloc 0 hk, Nat.add_zero]
    exact hbase
  have hbyte : ∀ i < m, ∀ j < k, i*k+j < k*m := by
    intro i hi j hj
    have hs := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul, Nat.mul_comm m k] at hs
    omega
  have hj : ∀ i < m, ∀ j < k,
      (ℓ.env d c t).locate (.sp .global) 1 (n+i*k+j) = some (.heap a (n-A.base+i*k+j)) ∧
      ℓ.allocLoc 1 (n+i*k+j) = some (.heap a (n-A.base+i*k+j)) := by
    intro i hi j hj
    have hh := hbyte i hi j hj
    have halloc : ℓ.allocLoc 1 (n+i*k+j) = some (.heap a (n-A.base+i*k+j)) := by
      rw [allocLoc_eq ℓ haA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos hdis]
      congr 2
      omega
    refine ⟨?_,halloc⟩
    rw [Nat.add_assoc, hloc _ hh, ← Nat.add_assoc]
    exact halloc
  let fps := (List.range m).map fun i => (List.range k).map fun j => Loc.heap a (n-A.base+i*k+j)
  refine ⟨fps,?_,?_⟩
  · have hmap : (List.range m).mapM (fun i =>
        (List.range k).mapM (fun j => (ℓ.env d c t).locate (.sp .global) 1 (n+i*k+j))) = some fps := by
      apply mapM_some
      intro i hi
      apply mapM_some
      intro j hj'
      exact (hj i (List.mem_range.mp hi) j (List.mem_range.mp hj')).1
    simp [Env.elems, ht, hmap]
  · intro i hi
    let fp := (List.range k).map fun j => Loc.heap a (n-A.base+i*k+j)
    refine ⟨fp, by simp [fps,fp,hi], by simp [fp], ?_⟩
    intro j l hl
    have hlen : j < k := (List.getElem?_eq_some_iff.mp hl).1.trans_le (by simp [fp])
    change ((List.range k).map fun j => Loc.heap a (n-A.base+i*k+j))[j]? = some l at hl
    rw [List.getElem?_map, List.getElem?_range hlen, Option.map_some] at hl
    exact (Option.some.inj hl) ▸ (hj i hi j hlen).2

private theorem env_locate_cases (hn : ∀ v ∈ d.V.vars, v.space ≠ .shared)
    {c t n : Nat} {l : Loc} {sp : Space} (hsp : sp = .param ∨ sp = .global)
    (h : (ℓ.env d c t).locate (.sp sp) 1 n = some l) :
    (sp = .global ∧ ℓ.allocLoc 1 n = some l) ∨
      ∃ v ∈ d.V.vars, v.space = sp ∧ v.base ≤ n ∧ l = .byte v.name none (n-v.base) := by
  have hv : d.vars ℓ.dyn = d.V := by
    unfold KDecoded.vars
    congr 1
    conv_rhs => rw [← List.map_id d.V.vars]
    apply List.map_congr_left
    intro v hm
    simp [hn _ hm]
  rcases hsp with rfl | rfl
  · change ((d.vars ℓ.dyn).locate c t .param 1 n) = some l at h
    rw [hv] at h
    obtain ⟨v,hm,hs,hb,_,he⟩ := located_var h
    exact .inr ⟨v,hm,hs,hb,he⟩
  · change (match (d.vars ℓ.dyn).locate c t .global 1 n with
      | some l' => some l'
      | none => ℓ.allocLoc 1 n) = some l at h
    rw [hv] at h
    cases hv' : d.V.locate c t .global 1 n with
    | none => exact .inl ⟨rfl,by simpa [hv'] using h⟩
    | some l' =>
      have : l' = l := by simpa [hv'] using h
      subst l'
      obtain ⟨v,hm,hs,hb,_,he⟩ := located_var hv'
      exact .inr ⟨v,hm,hs,hb,he⟩

theorem global_not_param (hn : ∀ v ∈ d.V.vars, v.space ≠ .shared)
    (hname : (d.V.vars.map (·.name)).Nodup) {c t n : Nat} {l : Loc}
    (hl : (ℓ.env d c t).locate (.sp .global) 1 n = some l) : ¬d.ParamByte l := by
  rintro ⟨q,hq,b,_,rfl⟩
  rcases env_locate_cases hn (.inr rfl) hl with ⟨_,h⟩ | ⟨v,hv,hg,_,he⟩
  · obtain ⟨_,_,_,_,_,h⟩ := allocLoc_byte h
    cases h
  · obtain ⟨hq,hp⟩ := List.mem_filter.mp hq
    have hsame := List.inj_on_of_nodup_map hname hq hv (Loc.byte.inj he).1
    subst v
    simp [hg] at hp

/-- Distinct addresses in the parameter or global window name distinct bytes. -/
theorem window_unaliased (hn : ∀ v ∈ d.V.vars, v.space ≠ .shared)
    (hname : (d.V.vars.map (·.name)).Nodup) (c t : Nat) {sp : Space}
    (hsp : sp = .param ∨ sp = .global) : (ℓ.env d c t).Unaliased (.sp sp) := by
  intro n l hl
  rcases env_locate_cases hn hsp hl with ⟨_, h⟩ | ⟨v,hv,_,hb,rfl⟩
  · obtain ⟨k,A,hA,h1,h2,rfl⟩ := allocLoc_byte h
    refine ⟨rfl,fun m hm => ?_⟩
    rcases env_locate_cases hn hsp hm with ⟨_, h'⟩ | ⟨_,_,_,_,he⟩
    · exact KLaunch.allocLoc_inj h' h
    · cases he
  · refine ⟨rfl,fun m hm => ?_⟩
    rcases env_locate_cases hn hsp hm with ⟨_, h'⟩ | ⟨v',hv',_,hb',he⟩
    · obtain ⟨_,_,_,_,_,h⟩ := allocLoc_byte h'
      cases h
    · obtain ⟨hname',_,hoff⟩ := Loc.byte.inj he
      have hsame := List.inj_on_of_nodup_map hname hv hv' hname'
      subst v'
      omega

theorem written_sub {p n a k : Nat} (h : ℓ.Written p n) (hlo : p ≤ a) (hhi : a+k ≤ p+n) :
    ℓ.Written a k := by
  obtain ⟨A,hA,h1,h2,hbytes⟩ := h
  refine ⟨A,hA,by omega,by omega,fun j hj => ?_⟩
  have h := hbytes (a-p+j) (by omega)
  rwa [show p-A.base+(a-p+j) = a-A.base+j by omega] at h

private theorem bytesNum_range (f : Nat → Nat) (k : Nat) :
    bytesNum ((List.range k).map fun j => .num (f j)) =
      ((List.range k).map fun j => f j * 256 ^ j).sum := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, bytesNum, Val.toNat,
      List.sum_cons,pow_zero,Nat.mul_one]
    rw [ih (fun j => f j.succ)]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [pow_succ']
    exact Nat.mul_left_comm _ _ _

private theorem find_alloc (ha : ℓ.Admits d) {A : Alloc} {p k : Nat}
    (hA : A ∈ ℓ.allocs) (hlo : A.base ≤ p) (hhi : p+k ≤ A.base+A.size) (hk : 0 < k) :
    ℓ.allocs.find? (fun A' => A'.base ≤ p ∧ p+k ≤ A'.base+A'.size) = some A := by
  obtain ⟨a,haA⟩ := List.mem_iff_getElem?.mp hA
  have hsome : (ℓ.allocs.find? (fun A' => A'.base ≤ p ∧ p+k ≤ A'.base+A'.size)).isSome :=
    List.find?_isSome.mpr ⟨A,hA,by simp [hlo,hhi]⟩
  obtain ⟨A',hA'⟩ := Option.isSome_iff_exists.mp hsome
  have hm := List.mem_of_find?_eq_some hA'
  have hcond := List.find?_some hA'
  have ⟨hlo',hhi'⟩ : A'.base ≤ p ∧ p+k ≤ A'.base+A'.size := of_decide_eq_true hcond
  obtain ⟨a',ha'⟩ := List.mem_iff_getElem?.mp hm
  have he : a'=a := by
    by_contra hne
    rcases ha.2.2.2.2.2.1 a' a A' A ha' haA hne with hh | hh <;> omega
  subst a'
  rw [haA] at ha'
  cases ha'
  exact hA'

private theorem alloc_encoding {A : Alloc} {p : Nat}
    (hinit : ∀ j < 4, (A.init (p - A.base + j)).isSome) :
    let w := ((List.range 4).map fun j =>
      ((A.init (p - A.base + j)).map Fin.val).getD 0 * 256^j).sum
    (∀ j < 4, (A.init (p - A.base + j)).map Fin.val = some (w / 256^j % 256)) ∧ w < 256^4 := by
  let f : Nat → Nat := fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0
  let vs : List Val := (List.range 4).map fun j => .num (f j)
  have hbyte : ∀ v ∈ vs, ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (hinit j (List.mem_range.mp hj))
    exact ⟨b.val,b.isLt,by simp [f,hb]⟩
  change (∀ j < 4, _ = some (((List.range 4).map fun j => f j * 256^j).sum / 256^j % 256)) ∧
    ((List.range 4).map fun j => f j * 256^j).sum < 256^4
  rw [← bytesNum_range f 4]
  constructor
  · intro j hj
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (hinit j hj)
    have hval : vs[j]? = some (.num b.val) := by simp [vs,f,hj,hb]
    have hh := Val.num.inj (bytesNum_byte hbyte j _ hval)
    rw [hb,Option.map_some]
    change some b.val = some (bytesNum vs / 256^j % 256)
    exact congrArg some hh
  · have hlen : vs.length = 4 := by simp [vs]
    have h := bytesNum_lt hbyte
    rwa [hlen] at h

private theorem selected_value {α β : Type} (f : α → β) (b : β) {o : Option α} {a : α}
    (h : o = some a) : (o.map f).getD b = f a := by
  cases h
  rfl

private theorem word_eq {A : Alloc} {p : Nat}
    (h : ℓ.allocs.find? (fun A' => A'.base ≤ p ∧ p+4 ≤ A'.base+A'.size) = some A) :
    ℓ.word p = ((List.range 4).map fun j =>
      ((A.init (p-A.base+j)).map Fin.val).getD 0 * 256^j).sum :=
  selected_value (α := Alloc) (β := Nat) (fun a => ((List.range 4).map fun j =>
    ((a.init (p-a.base+j)).map Fin.val).getD 0 * 256^j).sum) 0 h

private theorem word_transport {p w : Nat} (he : ℓ.word p = w)
    (hh : ℓ.Holds p 4 w) (hw : w < 256^4) : Word ℓ p := by
  have hpow : (256:Nat)^4 = 2^32 := by decide
  refine ⟨(congrArg (ℓ.Holds p 4) he).mpr hh,?_⟩
  calc
    ℓ.word p = w := he
    _ < 256^4 := hw
    _ = 2^32 := hpow

/-- An initialized four-byte range holds its little-endian word at the width of the load. -/
theorem written_word (ha : ℓ.Admits d) {p : Nat} (h : ℓ.Written p 4) : Word ℓ p := by
  obtain ⟨A,hA,hlo,hhi,hinit⟩ := h
  obtain ⟨hb,hrange⟩ := alloc_encoding (A := A) (p := p) hinit
  let w := ((List.range 4).map fun j => ((A.init (p-A.base+j)).map Fin.val).getD 0 * 256^j).sum
  have he : ℓ.word p = w := word_eq (find_alloc ha hA hlo hhi (Nat.zero_lt_succ 3))
  exact word_transport he ⟨A,hA,hlo,hhi,hb⟩ hrange

end Lachesis.SealKV
