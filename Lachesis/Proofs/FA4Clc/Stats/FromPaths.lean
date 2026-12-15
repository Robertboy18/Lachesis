import Proofs.FA4Clc.Stats.Access
import Proofs.FA4Clc.Paths.Visits

/-!
# The two participants in a row exchange

A softmax lane stores its own row. A correction lane loads its row
in each half. In the tail both also access the second array. Check
which rows of the path contain scalar instructions, then recover
the addressing operand and the order of each actual visit.
-/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow Flow.Barriers
open FA4 (Point Thread Profile)
open Paths (Row rowAt)

/-- A scalar site is always observed. Every occurrence is in the
additional data instructions, either after the peel or in the tail. -/
private theorem observed :
    (∀ pc ∈ sites, Paths.recorder.keep pc) ∧
    ∀ (t : Fin 512) (won : Bool), ∀ r ∈ Paths.rows, ∀ pc ∈ sites, pc ∈ r.pcs t won →
      t.val < 384 ∧ (r matches .more .. | .tail ..) ∧ pc ∈ r.extra (t.val/32) := by
  native_decide

variable {ℓ : KLaunch} {w : Work ℓ} {t : Thread ℓ} {i z pc : Nat}
  {won wr : Bool} {c : Cell w} {p : Point}

private theorem at_body (hi : i ≤ w.stream.extra) (hz : z+1 ≤ w.extra i) :
    ∃ turn, rowAt w i (z+1) = .more (decide (z+1 ≤ w.masks i)) turn :=
  ⟨decide (z+1 = w.masks i+1),by simp [rowAt,hi,hz]⟩

private theorem at_tail (hi : i ≤ w.stream.extra) (last : z+1 = 1+w.extra i) :
    ∃ turn, rowAt w i (z+1) = .tail turn :=
  ⟨decide (w.extra i ≤ w.masks i),by simp [rowAt,hi,show ¬z+1 ≤ w.extra i by omega]⟩

private theorem single (last : c.z+1 ≠ 1+w.extra c.i) : c.extra = false := by
  cases he : c.extra with
  | false => rfl
  | true => exact (last ((congrArg (· + 1) (c.tail he)).trans (Nat.add_comm _ _))).elim

private theorem mandatory (use : c.Uses t wr) (won : Bool) :
    Paths.listed w t.2 won (c.point wr) := by
  change Routing.visits w c.i (c.z+1) ∧
    (c.point wr).pc ∈ (rowAt w c.i (c.z+1)).pcs t.2 won
  refine ⟨.inl ⟨c.tile,Nat.succ_le_succ c.key⟩,?_⟩
  rw [Row.pcs,List.mem_mergeSort]
  apply List.mem_append_right
  have hb := c.bound
  have hz := c.key
  cases wr with
  | true =>
    have lane : t.2.val = c.row := use.2
    have low : t.2.val/32 < 8 := by omega
    by_cases last : c.z+1 = 1+w.extra c.i
    · obtain ⟨_,row⟩ := at_tail c.tile last
      rw [row]
      cases he : c.extra <;> simp [Row.extra,Cell.point,low,last,he]
    obtain ⟨_,row⟩ := at_body (z := c.z) c.tile (by omega)
    rw [row]
    by_cases mask : c.z+1 ≤ w.masks c.i <;> simp [Row.extra,Cell.point,low,last,mask]
  | false =>
    have lane : t.2.val = 256+c.row%128 := use.2
    have low : ¬t.2.val/32 < 8 := by omega
    have high : t.2.val/32 < 12 := by omega
    have half : c.row/128 = 0 ∨ c.row/128 = 1 := by omega
    by_cases last : c.z+1 = 1+w.extra c.i
    · obtain ⟨_,row⟩ := at_tail c.tile last
      rw [row]
      rcases half with hg|hg <;> cases he : c.extra <;>
        simp [Row.extra,Cell.point,low,high,last,he,hg]
    obtain ⟨_,row⟩ := at_body (z := c.z) c.tile (by omega)
    rw [row]
    rcases half with hg|hg <;> simp [Row.extra,Cell.point,low,high,last,hg]

private theorem requested (use : c.Uses t wr) :
    Paths.scalar t.2.val (c.point wr).pc = some (c.request wr) := by
  have hb := c.bound
  cases wr with
  | true =>
    have lane : t.2.val = c.row := use.2
    by_cases last : c.z+1 = 1+w.extra c.i
    · cases he : c.extra <;> simp [Paths.scalar,Cell.point,Cell.request,last,lane,he]
    by_cases mask : c.z+1 ≤ w.masks c.i <;>
      simp [Paths.scalar,Cell.point,Cell.request,last,lane,mask,single last]
  | false =>
    have lane : t.2.val = 256+c.row%128 := use.2
    rcases (show c.row/128 = 0 ∨ c.row/128 = 1 by omega) with hg|hg
    · have row : t.2.val%128 = c.row := by omega
      by_cases last : c.z+1 = 1+w.extra c.i
      · cases he : c.extra <;> simp [Paths.scalar,Cell.point,Cell.request,last,row,hg,he]
      simp [Paths.scalar,Cell.point,Cell.request,last,row,hg,single last]
    have row : 128+t.2.val%128 = c.row := by omega
    by_cases last : c.z+1 = 1+w.extra c.i
    · cases he : c.extra <;> simp [Paths.scalar,Cell.point,Cell.request,last,row,hg,he]
    simp [Paths.scalar,Cell.point,Cell.request,last,row,hg,single last]

private theorem operand (use : c.Uses t wr) (won : Bool) :
    Paths.values w t.2 won (c.point wr) = some [1024+(c.request wr).addr] := by
  have large : 3400 ≤ (c.point wr).pc := by
    cases wr <;> simp [Cell.point] <;> (try split_ifs) <;> omega
  change Paths.data t.2.val won (c.z+1 == 1) ((w.keyStart c.i+(c.z+1))%6) (c.point wr).pc = _
  unfold Paths.data
  split
  · rename_i bad
    simp at bad
    omega
  split
  · rename_i bad
    simp at bad
    omega
  rw [requested use]
  rfl

set_option maxHeartbeats 800000 in
private theorem producer (home : t.1 = w.home) (soft : t.2.val < 256)
    (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (mem : pc ∈ ((rowAt w i (z+1)).extra (t.2.val/32)).filter sites.contains) :
    ∃ c : Cell w, c.Uses t true ∧ (⟨i+1,z+1,pc⟩ : Point) = c.point true := by
  let a : Cell w := ⟨i,z,t.2.val,false,hi,hz,by simp,soft⟩
  have low : t.2.val/32 < 8 := by omega
  by_cases last : z+1 = 1+w.extra i
  · let b : Cell w := ⟨i,z,t.2.val,true,hi,hz,fun _ => by omega,soft⟩
    obtain ⟨turn,row⟩ := at_tail hi last
    rw [row] at mem
    have hit : pc ∈ [(a.point true).pc,(b.point true).pc] := by
      simp only [a,b,Cell.point,last,ite_true]
      cases turn <;> simp only [Row.extra,low,ite_true] at mem <;> exact mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact ⟨a,⟨home,rfl⟩,rfl⟩
    exact ⟨b,⟨home,rfl⟩,rfl⟩
  obtain ⟨turn,row⟩ := at_body (z := z) hi (by omega)
  rw [row] at mem
  have hit : pc ∈ [(a.point true).pc] := by
    simp only [a,Cell.point,last,ite_true,ite_false]
    cases turn <;> by_cases masked : z+1 ≤ w.masks i <;>
      simp only [Row.extra,low,masked,ite_true,ite_false,decide_true,decide_false] at mem ⊢ <;>
      exact mem
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨a,⟨home,rfl⟩,rfl⟩

set_option maxHeartbeats 800000 in
private theorem consumer (home : t.1 = w.home) (low : 256 ≤ t.2.val) (high : t.2.val < 384)
    (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (mem : pc ∈ ((rowAt w i (z+1)).extra (t.2.val/32)).filter sites.contains) :
    ∃ c : Cell w, c.Uses t false ∧ (⟨i+1,z+1,pc⟩ : Point) = c.point false := by
  let a : Cell w := ⟨i,z,t.2.val%128,false,hi,hz,by simp,by omega⟩
  let b : Cell w := ⟨i,z,128+t.2.val%128,false,hi,hz,by simp,by omega⟩
  have lane₀ : t.2.val = 256+(t.2.val%128)%128 := by omega
  have lane₁ : t.2.val = 256+(128+t.2.val%128)%128 := by omega
  have g₀ : (t.2.val%128)/128 = 0 := by omega
  have g₁ : (128+t.2.val%128)/128 = 1 := by omega
  have ge : ¬t.2.val/32 < 8 := by omega
  have lt : t.2.val/32 < 12 := by omega
  by_cases last : z+1 = 1+w.extra i
  · let a' : Cell w := ⟨i,z,t.2.val%128,true,hi,hz,fun _ => by omega,by omega⟩
    let b' : Cell w := ⟨i,z,128+t.2.val%128,true,hi,hz,fun _ => by omega,by omega⟩
    obtain ⟨turn,row⟩ := at_tail hi last
    rw [row] at mem
    simp only [Row.extra,ge,lt,ite_false,ite_true] at mem
    have hit : pc ∈ [(a.point false).pc,(a'.point false).pc,
        (b.point false).pc,(b'.point false).pc] := by
      simp only [a,b,a',b',Cell.point,last,Bool.false_eq_true,ite_false,ite_true,g₀,g₁]
      exact mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact ⟨a,⟨home,lane₀⟩,rfl⟩
    · exact ⟨a',⟨home,lane₀⟩,rfl⟩
    · exact ⟨b,⟨home,lane₁⟩,rfl⟩
    exact ⟨b',⟨home,lane₁⟩,rfl⟩
  obtain ⟨turn,row⟩ := at_body (z := z) hi (by omega)
  rw [row] at mem
  simp only [Row.extra,ge,lt,ite_false,ite_true] at mem
  have hit : pc ∈ [(a.point false).pc,(b.point false).pc] := by
    simp only [a,b,Cell.point,last,Bool.false_eq_true,ite_false,ite_true,g₀,g₁]
    exact mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · exact ⟨a,⟨home,lane₀⟩,rfl⟩
  exact ⟨b,⟨home,lane₁⟩,rfl⟩

private theorem locate (home : t.1 = w.home) (lt : t.2.val < 512)
    (mem : Paths.listed w t.2 won p) (site : p.pc ∈ sites) :
    ∃ c : Cell w, ∃ wr, c.Uses t wr ∧ p = c.point wr := by
  have check := observed.2 ⟨_,lt⟩ won
  obtain ⟨_|i,z,pc⟩ := p
  · have no := (check .initial List.mem_cons_self _ site mem.2).2.1
    contradiction
  obtain ⟨visit,atRow⟩ := mem
  obtain ⟨lim,kind,extra⟩ := check _ (Paths.valid_rows visit) _ site atRow
  have bound : i ≤ w.stream.extra ∧ z ≤ w.extra i+1 := by
    rcases visit with h|⟨rfl,rfl⟩
    · exact h
    simp [rowAt] at kind
  cases z with
  | zero => simp [rowAt,bound.1] at kind
  | succ z =>
    have key : z ≤ w.extra i := Nat.le_of_succ_le_succ bound.2
    have codes : pc ∈ ((rowAt w i (z+1)).extra (t.2.val/32)).filter sites.contains :=
      List.mem_filter.mpr ⟨extra,List.contains_iff_mem.mpr site⟩
    by_cases soft : t.2.val < 256
    · obtain ⟨c,h⟩ := producer home soft bound.1 key codes
      exact ⟨c,true,h⟩
    obtain ⟨c,h⟩ := consumer home (Nat.le_of_not_lt soft) lim bound.1 key codes
    exact ⟨c,false,h⟩

variable {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem Execution.ofPaths (H : Paths.ProfileOf tape win v f)
    (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (input : Input.Execution w f tape G) :
    Execution w f tape G := by
  refine ⟨input,?_,?_,?_⟩
  · intro t c wr use
    exact H.earlier home use.1 (mandatory use _)
  · intro t n atC hit site
    have mem := H.entered hit (observed.1 _ site)
    have here : Work.ofStream (ℓ := ℓ) t.1 (v t.1) = w := by rw [atC]; exact home.symm
    rw [here] at mem
    exact locate atC (Nat.lt_of_lt_of_eq t.2.isLt input.matrix.threads) mem site
  intro t n mask i c wr hit use pos line
  rw [← H.pc hit,pos] at line
  have actual := H.seen home use.1 hit pos (mandatory use _) line
  rw [operand use] at actual
  split at actual
  · exact actual
  contradiction

end Lachesis.FA4Clc.Proof.Stats
