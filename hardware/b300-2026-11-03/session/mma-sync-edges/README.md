# mma-sync-edges: result

Proposed by a subagent of the measuring session from the newest designs (its proposal is `proposal.md`), reviewed before running, run on <b300-node> GPU 7 (B300, sm_103a, CUDA 13.3, built with `-gencode arch=compute_103a,code=sm_103a`); raw output `out.txt`. Claims reviewed by a fresh critic against the output.

All 36 probes (f16 accumulator rounding and window, f16 overflow and subnormal output, subnormal inputs, tf32 register decode and `cvt.rna.tf32`) matched the MMA-Sim predictor; layout self-check exact. Licenses: leave `mma.sync` numerics to the measured MMA-Sim relation; no exact or sequential-sum promise.
