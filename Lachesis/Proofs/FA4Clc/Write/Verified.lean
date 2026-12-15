import Proofs.FA4Clc.Write.Formula
import Proofs.Kit.Barriers.Continue.Grants
import Proofs.Kit.Barriers.Continue.Tiles
import Proofs.Kit.Barriers.Continue.Products
import Proofs.Kit.Barriers.Continue.Queries

/-! # All remaining continuation sites on all lanes and both election outcomes -/

namespace Lachesis.FA4Clc.Proof.Out

open Flow Flow.Barriers Flow.Barriers.Walk Front

def remaining (i : Instr Nat) :=
  Footprints.pending i && !Queries.field i && !GrantSlot.operation i &&
    (Products.sources i).isNone && (Tiles.sources i).isNone

def audit (d : KDecoded) :=
  let w := spec 0 false
  (d.params[8]?.map (·.base) == some 2359296) &&
    d.body.all (fun x => !(remaining x.2) || (sources x.2).isSome) &&
    (w.slice control d.body 32).any fun p =>
      w.ready p d.body && broadcasts d p && description.crew.lanes.all fun l =>
        let t := (l.start.constants.lookup 0).getD 0
        (spec t l.inp.elected).verified p l.inp (entry t) 2048

theorem verified : (decodeKernelText text).toOption.map audit = some true := by native_decide

#print axioms verified
end Lachesis.FA4Clc.Proof.Out
