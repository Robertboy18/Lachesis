import Proofs.Kit.Barriers.Dispatch.Monitor
import Proofs.Kit.Barriers.Dispatch.Mailbox

/-! # The records of the two-counter mailbox -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front Exec.Protocol

/-- An operation on the mailbox has a specific record. A quiet step
may read the mailbox but cannot write any byte of its reserved band. -/
def Record (m : Monitor) (v : String) (base c : Nat) (q : Cursor) (r : StepOut Loc) :
    Signal → Prop
  | .quiet => ∀ home byte, m.band.first ≤ base+byte ∧ base+byte < m.band.stop →
    (∀ st ∈ r.own, ∀ b, .acc b ∈ st → b.op.writes → Loc.byte v (some (home,none)) byte ∉ b.fp) ∧
      ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes → Loc.byte v (some (home,none)) byte ∉ b.fp
  | .init f =>
    ∃ k : MbCount, k.val = (if f then 1 else m.lanes) ∧
      r = ⟨[[.acc ⟨LocalWord.fp v c (.mb ((if f then m.full else m.empty)-base)),.fresh k⟩]],[]⟩
  | .expect =>
    ∃ y, r = ⟨[[.acc ⟨LocalWord.fp v c (.mb (m.full-base)),
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 16) (some .ret) y⟩]],[]⟩
  | .send =>
    ∃ response y, r = ⟨[[.issue (.tryCancel response)]],
      [[⟨span v c (m.box-base) 16,.write .weak response⟩,
        .signal (LocalWord.fp v c (.mb (m.full-base))) (.mb 0 (-16)) y]]⟩
  | .wait f =>
    let fp := LocalWord.fp v c (.mb ((if f then m.full else m.empty)-base))
    let bit := if f then q.odd else !q.odd
    ∃ y z, r = ⟨[[.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity bit)) y⟩],
      [.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity bit)) z⟩]],[]⟩
  | .ack =>
    ∃ y, r = ⟨[[.acc ⟨LocalWord.fp v c (.mb (m.empty-base)),
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) y⟩]],[]⟩

end Lachesis.Flow.Barriers.Mailbox.Monitor
