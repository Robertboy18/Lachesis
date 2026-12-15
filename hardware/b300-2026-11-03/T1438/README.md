# T1438 (ptxas name scoping, compile only): 37 scope probes, each accepted or rejected alike by ptxas 12.9, 13.0, 13.1, 13.2 and 13.3

**Result.** Each of the 37 probes (`.target sm_100a`, PTX ISA 8.7 or 8.8) compiles the same way under every version run: 182 compiles, 36 probes under all five versions and `s4_label_and_reg_same_name` under 12.9 and 13.3; no probe's versions disagree. 28 are accepted and 9 rejected. The outcome is ptxas's acceptance, exit status 0 or 255 with its first diagnostic; nothing was run, and code generation and module load are not separated from parsing.

**Accepted** (exit 0 at every version):
- `fnscope/`: `fn_ref_control` (an entry moves the address of a `.func k` into a register); `fn_before_local` (then declares `.local .u32 k` in a nested block); `fn_then_local_same_block` (then declares `.local .u32 k` later in the entry's own block).
- `resq/`: `q1a_write_clock_hi` (declares `.reg .u32 %clock_hi` and writes it); `q1b_decl_before_read` (declares it, then reads it); `q1c_read_decl_after` (reads `%clock_hi`, then declares the `.reg`); `q1d_control` (reads `%clock_hi` undeclared); `q1e_shared_decl_before` (declares `.shared .u32 %clock_hi`, then reads it with `mov`); `q2a_entry_addr` (moves the entry's own name into a register); `q2b_entry_addr_then_local` (then declares `.local .u32` of that name); `q3b_bt_same_scope` (`brx.idx` names a `.branchtargets` label declared before it in its own block); `q3d_warpsz_control` (reads `WARP_SZ`).
- `labq/`: `l1_bt_nested` (`.branchtargets L` with a label `L` in a nested block and another in the entry's block); `l2_bra_nested` (`bra L`, the same two labels); `l3_bt_flat` and `l4_bra_flat` (one label `L`); `l6_nested_before_bra` (the nested `L` placed before the `bra`).
- `labq2/`: `l8_bt_backward` (the `.branchtargets` label declared before `brx.idx`).
- `shadowq/`: `s2_control_renamed` (a `.param .u32 p` beside a module-level `.global .u32 g`; `st.global [g]`).
- `ptxas-scope/`: `blk_before` (a module-level `.shared s` declared before the entry, a block `.shared s` after the store to `[s]`); `decl_then_use_laneid` and `decl_then_use_smid` (a `.reg` named `%laneid` or `%smid` declared, then read); `du_laneid` and `du_smid` (the same, the value stored); `use_then_decl_laneid` and `use_then_decl_smid` (read, then the `.reg` declared); `ut_laneid` and `ut_smid` (the same, the value stored).

**Rejected** (exit 255 at every version):
- `resq/q3a_bt_sibling`: `brx.idx` names a `.branchtargets` label declared in a nested block: "Arguments mismatch for instruction 'brx.idx'".
- `resq/q3c_warpsz_decl`: `.reg .u32 WARP_SZ`: "Parsing error near 'WARP_SZ': syntax error".
- `labq/l5_dup_same_scope`: two labels `L` in one block: "Duplicate definition of label 'L'".
- `labq2/l7_bt_forward`: `brx.idx` names a `.branchtargets` label declared after it: "Arguments mismatch for instruction 'brx.idx'".
- `shadowq/s1_param_shadows_global`: a `.param .u32 g` beside a module-level `.global .u32 g`; inside the entry `g` names the formal, so `st.global.u32 [g]` fails: "State space mismatch between instruction and address in instruction 'st'".
- `ptxas-scope/blk_after`: a store to `[s]` before the block's `.shared s` and before the module-level `s` declared after the entry: "Illegal operand type to instruction 'st'".
- `ptxas-scope/fwd`: `mov.u64` of a `.global g` declared after the entry: "Arguments mismatch for instruction 'mov'".
- `s3_body_reg_named_like_formal`: `.reg .u64 p` in the body of an entry with formal `p`: "Duplicate definition of variable 'p'".
- `s4_label_and_reg_same_name`: a `.reg .u32 L` and a label `L` in one body: "Duplicate definition of label 'L'" (12.9 and 13.3).

**Status.** `CO`/ptxas: the acceptance and rejection of all 37 probes, the same under ptxas 12.9–13.3. What an accepted name denotes at run time is not tested here.

**Open questions.** Whether an accepted program's name denotes what the front end reads (the function address, the special register or the declared `.reg`) at run time; parser acceptance against later code generation and module load.

**Files.** The run folders `fnscope/`, `resq/`, `labq/`, `labq2/`, `shadowq/` and `ptxas-scope/` hold the probe sources; `names-matrix/` holds `matrix.txt` (one line per probe and version: source, ptxas version, exit status, first diagnostic) and the sources of `s3_body_reg_named_like_formal` and `s4_label_and_reg_same_name`.
