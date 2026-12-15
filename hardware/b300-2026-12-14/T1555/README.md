# T1555. Packed single-precision contraction on sm_100a

Status CO (compiler evidence). No GPU was launched. Dependencies are PTX 8.8 and the named ptxas releases targeting `sm_100a`.

[packed-mul-sub.ptx](packed-mul-sub.ptx) multiplies two packed parameters, subtracts a third, and writes the packed result. The marked twin gives each operation its own `.rn` (S:11662–11667, S:11776–11781). Assemble and disassemble both with each ptxas release:

```sh
sed -e 's/mul\.f32x2/mul.rn.f32x2/' -e 's/sub\.f32x2/sub.rn.f32x2/' packed-mul-sub.ptx > marked.ptx
for src in packed-mul-sub.ptx marked.ptx packed-bar-count.ptx; do
    ptxas --fmad=false -arch=sm_100a "$src" -o "${src%.ptx}.cubin"
    cuobjdump --dump-elf "${src%.ptx}.cubin" | rg -m 1 'Tool Version'
    nvdisasm "${src%.ptx}.cubin" | rg 'FFMA2|FMUL2|FADD2|BAR\.SYNC'
done
```

| ptxas | Unmarked multiply/subtract | Explicit `.rn` on both |
| --- | --- | --- |
| 12.9.41 | `FFMA2` | `FFMA2` |
| 12.9.86 | `FFMA2` | `FFMA2` |
| 13.0.88 | `FFMA2` | `FFMA2` |
| 13.1.115 | `FMUL2`, `FADD2` | `FMUL2`, `FADD2` |
| 13.2.78 | `FMUL2`, `FADD2` | `FMUL2`, `FADD2` |
| 13.3.73 | `FMUL2`, `FADD2` | `FMUL2`, `FADD2` |

All rows used `--fmad=false`. The 12.9.41 row was assembled and disassembled locally. The other rows are from the batch review's cubins, with ptxas versions verified from the ELF headers and arithmetic verified by `nvdisasm`. The contracted store has `FFMA2 R2, R2.F32x2.HI_LO, R6.F32x2.HI_LO, -UR6.F32x2.HI_LO`; the separate store has `FMUL2 R2, R2.F32x2.HI_LO, R6.F32x2.HI_LO` followed by `FADD2 R2, R2.F32x2.HI_LO, -R8.F32x2.HI_LO`. Explicit `.rn` contraction is a compiler bug. T958 exercises a scalar `mul.f32` feeding `add.f32`, and supports no packed workaround.

[packed-bar-count.ptx](packed-bar-count.ptx) uses the sign of the packed result to select the count of `bar.sync` in a one-warp CTA. The 12.9.41 and 12.9.86 cubins contain `FFMA2` feeding the count of `BAR.SYNC.DEFER_BLOCKING 0x0, R0`. The archived 13.3.73 cubin instead has `FMUL2` and `FADD2` feeding the count. With both elements of the three parameters set to `0x3f800001`, `0x3f7ffffe` and `0x3f800000`, separate rounding gives zero, so the count is 32; contraction gives `0xa8800000`, so the count is 64. One warp can supply the former count (S:26690–26706). No hardware hang was measured.
