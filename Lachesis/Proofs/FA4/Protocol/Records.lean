import Proofs.FA4.Protocol.Role
import Proofs.FA4.Addresses

/-!
# The barrier projection of a record

A step at a labelled site contributes the particular access or unit signal
of its label. The payload of a transfer and unrelated instructions have no
part in the protocol. They only need to stay off the words it uses.
-/

namespace Lachesis.FA4

open Lachesis.Front

def mbFp (c b : Nat) := (List.range 8).map fun j => shared c (b+j)

def OffWord : Loc → Prop
  | .byte _ (some (_,none)) b => 240 ≤ b
  | .bar .. => False
  | _ => True

def OtherAccess {R : Type} {p : Perf} (a : Access Loc R p) : Prop :=
  (∀ l ∈ a.fp, OffWord l) ∧
    match a.op with
    | .fresh _ | .rmw _ (.mb ..) .. | .rmw _ .mbInc .. | .rmw _ (.bar ..) .. => False
    | .read _ (.wait (.past _)) _ | .read _ (.wait (.parity _)) _ | .read _ (.test (.parity _)) _ => False
    | _ => True

def OtherEv : Ev Loc → Prop
  | .acc a => OtherAccess a
  | .meet l .. => OffWord l
  | _ => True

def Records (c : Nat) (a : Option Act) (r : StepOut Loc) : Prop :=
  match a with
  | none =>
    (∀ s ∈ r.own, ∀ e ∈ s, OtherEv e) ∧
    (∀ u ∈ r.unit, ∀ x ∈ u, OtherAccess x)
  | some (.init b count) =>
    ∃ n : MbCount, n.val = count ∧ r = ⟨[[.acc ⟨mbFp c b, .fresh n⟩]], []⟩
  | some (.arrive b n tx) =>
    ∃ v, r = ⟨[[.acc ⟨mbFp c b, .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩]], []⟩
  | some (.wait b parity) =>
    let test := Cond.parity (parity == 1)
    ∃ v w, r = ⟨[[.acc ⟨mbFp c b, .read (.strong .relaxed .cta) (.test test) v⟩],
      [.acc ⟨mbFp c b, .read (.strong .acquire .cta) (.wait test) w⟩]], []⟩
  | some (.commit b) =>
    ∃ v, r = ⟨[[.issue .commit]], [[.signal (mbFp c b) (.mb 1 0) v]]⟩
  | some (.load b) =>
    ∃ a₀ a₁ v rest,
      r = ⟨[[.issue .bulkMb]], [a₀ :: a₁ :: .signal (mbFp c b) (.mb 0 (-16384)) v :: rest]⟩ ∧
      OtherAccess a₀ ∧ OtherAccess a₁ ∧ ∀ a' ∈ rest, OtherAccess a'
  | some (.bar i count wait) =>
    ∃ id : Fin 16, ∃ s₀ s₁ u v,
      id.val = i ∧
      r = ⟨[s₀,s₁] ++ barEvs (.bar c id) (count, none) 0 (if count = 0 then 512 else count) 1 wait u v, []⟩ ∧
      (∀ e ∈ s₀, OtherEv e) ∧ (∀ e ∈ s₁, OtherEv e)

end Lachesis.FA4
