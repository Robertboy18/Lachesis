import Proofs.Kit.Events

/-!
# Discharging group waits

When a sufficient number of commits follow the issue, so do that many starting with the first commit after the issue. This formulation avoids having to show there is no intervening commit in a symbolic program.
-/

namespace Lachesis.Prog.ExecutesUpTo

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R}
  {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E}
  {i c b : E} {bulk : Bool} {k : Nat}

theorem group (hx : P.ExecutesUpTo runs G) (hi : G.po i c) (hb : G.po c b)
    (hc : G.IsCommitGroup bulk c) (hk : G.NewerGroups bulk c b k) :
    G.GroupComplete bulk i b k := by
  classical
  let candidate (m j : Nat) := ∃ e t r, G.ev e = .own t r j (.commitGroup bulk) ∧ r.2 = m ∧
    G.po i e ∧ G.po e b ∧ G.NewerGroups bulk e b k
  have h : ∃ m j, candidate m j := by
    obtain ⟨t,r,j,he⟩ := hc
    exact ⟨r.2,j,c,t,r,he,rfl,hi,hb,hk⟩
  have h' := Nat.find_spec h
  obtain ⟨e,t,r,he,hm,hi,hb,hk⟩ := Nat.find_spec h'
  refine ⟨e,hi,hb,⟨t,r,_,he⟩,?_,hk⟩
  rintro x hix hxe ⟨u,s,j,hx'⟩
  have hnew : G.NewerGroups bulk x b k := by
    cases k with
    | zero => exact trivial
    | succ k =>
      obtain ⟨a,ha,hab,hg,hk⟩ := hk
      exact ⟨a,hx.po_trans hxe ha,hab,hg,hk⟩
  have hh : candidate s.2 j := ⟨x,u,s,hx',rfl,hix,hx.po_trans hxe hb,hnew⟩
  obtain ⟨_,_,_,_,hro,-⟩ := hx
  obtain ⟨_,_,_,_,_,_,_,hx'',he',hp⟩ := hxe
  rw [hx'] at hx''
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Event.own.inj hx''
  rw [he] at he'
  obtain ⟨-,rfl,rfl,-⟩ := Event.own.inj he'
  rcases hp with hp | ⟨rfl,hp⟩
  · rw [hro] at hp
    exact Nat.find_min h (hp.2.trans_eq hm) ⟨_,hh⟩
  · exact Nat.find_min h' hp (hm ▸ hh)

end Lachesis.Prog.ExecutesUpTo
