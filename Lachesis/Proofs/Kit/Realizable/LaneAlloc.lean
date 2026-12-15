import Proofs.Kit.Realizable.LaneCore

/-!
# Allocator operations

Only the lead lane builds a span. For a free, choose the cell read after
the allocator access. For a grant, leave the base and the returned
values to the scheduler, which may have to wait for room.
-/

namespace Lachesis.Realizable.Lane

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s z : TState Reg} {r : StepOut Loc}
  {M : Mem} {ins : Offers}

theorem allocate (geo : Layout.Facts ℓ d) {addr n mt v b u w w' pv blk}
    (line : Live (ℓ.env d c t) s (.alloc addr n))
    (h : Instr.step (ℓ.env d c t) s (.alloc addr n) (mt,v,b,u,w,w',pv,blk) = some (r,z)) :
    ∃ x, legal (ℓ.env d c t) s x (.alloc addr n) ∧
      ∀ ins (M : Mem), M.Ok → Prepared d (ℓ.env d c t) s (.alloc addr n) x ins M := by
  -- A kernel's group has one side. For either choice of blk the hand-over
  -- stages map over the empty pair and the allocator takes only v.
  simp only [Instr.step,ℓ.sides d geo.paired,ℓ.pair_none d geo.paired,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.isSome_none,Bool.false_and,Bool.false_eq_true,ite_false] at h
  obtain ⟨x,hx,k,hk,la,hl,_,ha,ld,hd,h⟩ := h
  obtain ⟨_,hop,_⟩ := tcStep_cases h
  refine ⟨x,by simp [legal,hk],?_⟩
  intro ins M hm
  apply posted hm false
  intro a w
  simp only [duty,hk,Option.getD_some,Tail]
  split
  · rename_i lead
    simp only [lead,ite_true,Option.bind_eq_some_iff,Side.own,List.mapM_cons,List.mapM_nil,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some,mapM_some_self,Option.bind_fun_some] at hop
    obtain ⟨_,_,_,⟨cs,hcs,_⟩,_⟩ := hop
    refine ⟨la,ld,hl,fun _ he => ((geo.bytes hd).2.2 _ he).byte (by decide),⟨b,cs,hcs⟩,?_⟩
    intro v b cs u w' w'' fits span
    have hg := (Option.guard_eq_some' ()).mpr fits
    refine reply line (fullMask rfl) ((ins,a,w),v,b,u,w',w'',pv,false) (s' := some s) ?_ ?_ ?_
    · simp [Instr.step,hx,hk,hl,ha,hd,ℓ.sides d geo.paired,ℓ.pair_none d geo.paired,tcStep,lead,Side.own,hg,span,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  · rename_i other
    intro v'
    refine reply line (fullMask rfl) ((ins,a,w),v,b,u,w',v',pv,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hx,hk,hl,ha,hd,ℓ.sides d geo.paired,tcStep,other,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some,
        List.nil_append,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

theorem free (geo : Layout.Facts ℓ d) {addr n mt v u v₁ blk}
    (line : Live (ℓ.env d c t) s (.dealloc addr n))
    (h : Instr.step (ℓ.env d c t) s (.dealloc addr n) (mt,v,u,v₁,blk) = some (r,z)) :
    ∃ x, legal (ℓ.env d c t) s x (.dealloc addr n) ∧
      ∀ ins (M : Mem), M.Ok → Prepared d (ℓ.env d c t) s (.dealloc addr n) x ins M := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,x,hx,k,hk,la,hl,h⟩ := h
  obtain ⟨_,hop,_⟩ := tcStep_cases h
  have he : la = .alloc c := (Option.some.inj hl).symm
  refine ⟨Nat.pair x p,trivial,?_⟩
  intro ins M hm
  apply posted hm false
  intro a w
  by_cases lead : (ℓ.env d c t).leads
  · simp only [lead,ite_true,Option.bind_eq_some_iff] at hop
    obtain ⟨cs,hcs,_⟩ := hop
    obtain ⟨nd,_,hw⟩ := geo.span hcs (by decide) (Layout.units_bound hk).2
    intro N hn
    obtain ⟨v',hv⟩ := one d hn la
    let op := Upd.dealloc p k
    let V := N.put [la] ((op.eval v').getD v')
    have hv' : V.Ok := hn.put (fp := [la]) (by simp) _
    obtain ⟨u',hu⟩ := Single.read (d := d) hv' hw
    refine ⟨[[.acc ⟨[la],.rmw .weak op none v'⟩,.acc ⟨cs,.rmw .weak op none u'⟩]],?_,
      ⟨Single.okRead hv rfl rfl,Single.okRead hu rfl rfl,trivial⟩,
      hv'.put nd ((op.eval u').getD u'),?_⟩
    · refine reply line (fullMask rfl) ((ins,a,w),v',u',v',false) (s' := some s) ?_ ?_ ?_
      · simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,ite_true,hcs,Env.peerWait,Bool.false_eq_true,ite_false,
          Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.append_nil,check,op]
      · simp [Quiet]
      · rintro _ ⟨⟩
        exact ⟨rfl,rfl⟩
    · intro i j
      have no : Loc.bar i j ∉ cs := fun hm => (hw _ hm).not_bar
      change V.put cs _ (.bar i j) = N (.bar i j)
      simp [Mem.put,no,V,he]
  · apply instant
    refine reply line (fullMask rfl) ((ins,a,w),v,u,v,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.nil_append,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

theorem relinquish (hm : M.Ok) (line : Live (ℓ.env d c t) s .relinquish) :
    Prepared d (ℓ.env d c t) s .relinquish 0 ins M := by
  have hl : (ℓ.env d c t).alloc = some (.alloc c) := rfl
  apply posted hm false
  intro a w
  by_cases lead : (ℓ.env d c t).leads
  · apply update _ (.alloc c) .weak .relinquish (by simp)
    intro v
    refine reply line (fullMask rfl) ((ins,a,w),v,v,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hl,tcStep,lead,ite_true,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  · apply instant
    refine reply line (fullMask rfl) ((ins,a,w),.leftover,.leftover,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hl,tcStep,lead,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.nil_append,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

end Lachesis.Realizable.Lane
