import Proofs.Exist.Decoded

/-!
# A complete run on a one-dimensional launch

The decoded body supplies the cluster shape and the barrier counts.
The launch has no tensor maps.
-/

namespace Lachesis.Realizable

open Front

variable {d : KDecoded}

/-- A safe one-dimensional launch (`KLaunch.line`) of a checked kernel
whose CTA barriers name literal counts and reduce nothing has a complete execution. -/
theorem of_safe {text : String} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat}
    {allocs : List Alloc} (hs : ((KLaunch.line G B D args allocs).prog d).Safe)
    {code sr ps} (hb : checkText text code sr ps = true)
    (hi : code.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) :
    Realizable ((KLaunch.line G B D args allocs).prog d) := by
  have hI := KDecoded.is_of hb hd
  refine Exist.realizable_of_safe (Exist.fit_of_decoded hd hI.cluster
    (Exist.counts_of_immediate ?_) (Exist.syncs_of_immediate ?_) (by simp [Elements,KLaunch.line])) hs
  all_goals rwa [hI.body]

#print axioms of_safe

end Lachesis.Realizable
