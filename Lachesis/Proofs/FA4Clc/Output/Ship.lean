import Proofs.FA4Clc.Output.Log
import Proofs.FA4Clc.Output.Normalize
import Proofs.FA4Clc.Output.Store
import Proofs.FA4.Output.Ship

/-! # Publication of the normalized word and final global bytes -/

namespace Lachesis.FA4Clc.Proof.Tail

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ} {x : FA4.ThreadTape d runs t}
  {s r : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a}
  {u : Thread ℓ} {e : Nat}

open Output (Write Drain)
open FA4.Staging (oBase)
open FA4 (mapAt)
open FA4.Out (elemAddr vector_rf ship_bytes)

private theorem drain_rf (P : Path f (tape u) b n) (A : Tail H b u R s)
    {y x z : E} {l : Loc} (he : e < 128)
    (hw : Write w f G u b.tile b.g (e/8) (e%8/2) (zero ℓ) y)
    (hd : Drain w f G t b.tile b.g (e/64) z x)
    (hy : G.In y l) (hx : G.In x l) : G.rf y l x := by
  refine vector_rf (F:=fun t i g j k x => ∃ a, Write w f G t i g j k a x) (s:=t)
    H.matrix.admitted ?_ ⟨_,hw⟩ hd.inside hd.ev hy hx ?_
    (fun _ => hw.before_drain H.output hd le_rfl) ?_ ?_ ?_
  · rintro _ _ _ _ _ _ ⟨_,a⟩
    exact ⟨a.lane,a.component,a.range,a.byte,a.ev⟩
  · intro x wx hx hn
    obtain ⟨p,lo,hi,rfl⟩ := hw.range _ hy
    rw [hw.home] at hx
    have := b.hg
    unfold oBase at lo hi
    have use := H.uses (by omega) (.inr (by omega)) hn (.inr wx) hx
    rw [LocalUse,ite_eq_right (by omega),ite_eq_left (by omega)] at use
    cases use with
    | drain r => exact (r.read wx).elim
    | write a => exact ⟨_,_,_,_,_,_,a⟩
  · rintro i' x ⟨_,a⟩ lt
    exact a.before H.output hw (.inl (Nat.succ_lt_succ lt))
  · rintro x ⟨z,a⟩
    exact a.same H.output hw (congrArg b.tail (P.exclusive A he a.point.reached))
  · rintro _ _ ⟨_,a⟩ _ lt
    exact hd.before_write H.output a lt

theorem Path.ship (P : Path f (tape u) b n) (A : Tail H b u R s)
    {addr : Nat} {ls : List Loc} (he : e < 128)
    (ha : (mapAt ℓ d 8).bind (elemAddr · [e,i,h,a]) = some addr)
    (bytes : bytesAt ℓ addr 2 = some ls) :
    ∃ o < 2^16, (∀ v, Ends G ls v ↔ v = o) ∧
      Normalized ℓ e s (Result f G b true (u.2.val%128) e) o := by
  obtain ⟨x,v,hw,hv,calcO⟩ := P.normalize A he
  obtain ⟨a₀,cta,lane⟩ := H.matrix.lane (13*32) (by decide)
  obtain ⟨t,⟨home,warp,won⟩,-⟩ := f.unique a₀
  have home := home.trans cta
  have warp : t.2.val/32 = 13 := warp.trans (by rw [lane])
  have hq : e/64 < 2 := by omega
  obtain ⟨j,rec,step,pos,m,hm,ps,box,src,dst,word,rfl,source,_,sh,gl⟩ :=
    Output.sent H home warp won b.hg hq R.tile
  obtain ⟨issue,r,y,send,read,copy,-⟩ := H.matrix.events.store_events step
  have drain := Output.Drain.of_record home R.tile warp b.hg hq
    (f:=f) ⟨j,_,(List.getElem?_eq_some_iff.mp step).1,pos,send⟩ send read source
  have tile : FA4.Tile m := by
    obtain ⟨m',hm',ht⟩ := H.contract.maps 8 (by decide)
    cases Option.some.inj ((Option.mem_def.mp hm).symm.trans (Option.mem_def.mp hm'))
    exact ht
  rw [Option.mem_def.mp hm,Option.bind_some] at ha
  rw [Out.tile,R.head,R.batch,← R.row,
    show Out.base b.g (e/64) = 1024+(oBase b.g+16384*(e/64)) by unfold Out.base oBase; omega] at box
  have target : elemAddr m [e,256*(i/256)+128*b.g+u.2.val%128,h,a] = some addr := by
    rw [← A.row]
    exact ha
  obtain ⟨small,endv⟩ := ship_bytes H.matrix.events H.endpoints H.valid tile
    (H.shape.swizzle 8 (by decide) m hm) (H.locate t) (home.trans A.lane.home.symm)
    b.hg he box sh gl target bytes read copy hw.ev hv (fun _ => drain_rf P A he hw drain)
  exact ⟨_,small,endv,calcO⟩

#print axioms Path.ship
end Lachesis.FA4Clc.Proof.Tail
