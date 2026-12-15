import Front.Prog

/-! The B300 narrow merge entry extracted from the SealKV k4v4 module. -/

namespace Lachesis.SealKV

open Front

def text : String := include_str "../../../kernels/sealkv-reduce.ptx"

/-- The recorded entry decodes, with 34 unmarked floating-point operations. -/
theorem decodes : (decodeKernelText text).toOption.any (fun d => d.warned.unfused == 34) = true := by
  native_decide

#print axioms decodes

end Lachesis.SealKV
