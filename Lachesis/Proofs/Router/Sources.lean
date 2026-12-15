import Proofs.Router.Safety
import Proofs.Kit.Allocator.History

/-!
# Values of shared and private loads

A store to a word and a load of that word suffice. The source proof
gives the existence of a causally prior writer, and byte ownership
identifies it with the displayed store. The store and load may be
in different lanes.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {u t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j n : Nat} {fp : List Loc} {v : Val}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

@[simp] theorem sharedWord_length (c p : Nat) : (sharedWord c p).length = 4 := by
  unfold sharedWord
  split_ifs <;> simp

@[simp] theorem localWord_length (t : Fin ℓ.nctas × Fin ℓ.nthreads) (p : Nat) :
    (localWord t p).length = 4 := by simp [localWord]

/-- In an admitted run each load of a word previously stored by the
router returns that store's value, provided it fits the word. -/
theorem Stored.value (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hs : Stored (runs u) j fp n)
    (hread : (runs t)[i]? = some ⟨[[.acc ⟨fp,.read .weak .ret v⟩]],[]⟩)
    (hn : n < 2^(8*fp.length)) : v = .num n := by
  obtain ⟨k,-,hwrite⟩ := hs
  obtain ⟨w,hw⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨fp,.write .weak n⟩) hwrite rfl
  obtain ⟨r,hy⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨fp,.read .weak .ret v⟩) hread rfl
  have hw' : G.Writes w := by simp [Exec.Writes,Exec.acc?,hw,Op.writes]
  have hy' : G.Reads r := by simp [Exec.Reads,Exec.acc?,hy,Op.reads]
  have hf : G.fp w = G.fp r := by simp [Exec.fp,hw,hy,Ev.fp]
  have pw : Payload runs G w := .inr ⟨_,_,_,_,hw,hwrite⟩
  have byte {l : Loc} (hl : G.In w l) : ∃ p, l.ByteAt p := by
    rcases pw.place he ht hl with hb | ⟨_,_,hb,-⟩ <;> exact ⟨_,hb⟩
  have sole {x : E} {l : Loc} (hx : G.Writes x) (hi : ¬G.IsInit x)
      (hxl : G.In x l) (hrl : G.In r l) : x = w := by
    have hwl : G.In w l := by rwa [Exec.In,hf]
    obtain ⟨_,hb⟩ := byte hwl
    exact Payload.unique hc he ht (payload_at (checked_barrier hd) hr he ht hb hi (.inr hx) hxl)
      pw hx hw' hxl hwl
  obtain ⟨l,hwl⟩ := List.exists_mem_of_ne_nil _ (pw.nonempty he ht)
  have hrl : G.In r l := by rwa [Exec.In,← hf]
  obtain ⟨_,hb⟩ := byte hwl
  have py := payload_at (checked_barrier hd) hr he ht hb (Exec.not_init_own hy) (.inl hy') hrl
  rcases py.source hd hc hr he ha ht hy' hrl with ⟨-,h⟩ | ⟨x,hx,hi,hxl,hne,hcause⟩
  · exact (h w pw hw' hwl).elim
  obtain rfl := sole hx hi hxl hrl
  have eq : G.rv r = G.wv x := by
    refine ha.read_last hy' (Exec.not_init_own hy) (Exec.not_nc_acc hy) hx hi hf
      (.inr ⟨n,8,by simp [Exec.wv,hw,Exec.acc?],?_,?_⟩) hne hcause
      (fun h hiz hzl hrl _ hne => (hne (sole h hiz hzl hrl)).elim)
    · intro a hmem
      obtain ⟨_,hb⟩ := byte (l := a) (by rwa [Exec.In,hf])
      rw [he.space]
      cases a <;> simp only [Loc.ByteAt] at hb
      · exact spaceOf_byte_bits _ _ _ _
      · rfl
    · simpa only [Exec.fp,hy,Ev.fp] using hn
  simpa [Exec.rv,Exec.wv,Exec.acc?,hw,hy,Op.rv?] using eq

#print axioms Stored.value

end Lachesis.Router
