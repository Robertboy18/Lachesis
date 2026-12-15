# 13.3.73 witness: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=A threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G7 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=F threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G8 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G9 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=400`
- `calibration b_us=12.8978 cycles_per_ns=1.95241 spin_cycles=252 launches_per_sample=232`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1']
- noise floor (A/A, R over B): 1.0003 [1.0003, 1.0004], sd per round 0.0007
- calibration (CAL, +1% start spin): 1.0393 [1.0392, 1.0394]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 12.89 | 12.90 | 1.0003 [1.0003, 1.0004] | - | - | 1.0003 [1.0002, 1.0004] | 0.0007 | 0.01 | control |
| E | 12.89 | 13.08 | 1.0140 [1.0140, 1.0141] | 1.0137 [1.0136, 1.0138] | - | 1.0140 [1.0139, 1.0141] | 0.0007 | 0.03 | above 1% (over R) |
| A | 12.89 | 13.07 | 1.0140 [1.0139, 1.0140] | 1.0136 [1.0135, 1.0137] | 0.9999 [0.9998, 1.0000] (E) | 1.0141 [1.0140, 1.0142] | 0.0007 | -0.03 | free within 1% (over E) |
| G1 | 12.89 | 13.14 | 1.0189 [1.0188, 1.0190] | 1.0185 [1.0184, 1.0186] | 1.0048 [1.0047, 1.0049] (E) | 1.0189 [1.0188, 1.0190] | 0.0007 | -0.05 | free within 1% (over E) |
| G7 | 12.89 | 13.09 | 1.0154 [1.0153, 1.0154] | 1.0150 [1.0149, 1.0151] | 1.0013 [1.0012, 1.0014] (E) | 1.0154 [1.0153, 1.0155] | 0.0007 | -0.17 | free within 1% (over E) |
| F | 12.90 | 13.14 | 1.0186 [1.0186, 1.0187] | 1.0183 [1.0182, 1.0184] | 1.0046 [1.0045, 1.0047] (A) | 1.0187 [1.0186, 1.0187] | 0.0007 | -0.03 | free within 1% (over A) |
| G8 | 12.89 | 13.20 | 1.0239 [1.0238, 1.0240] | 1.0236 [1.0235, 1.0237] | 1.0098 [1.0097, 1.0098] (E) | 1.0239 [1.0238, 1.0240] | 0.0008 | -0.02 | free within 1% (over E) |
| G9 | 12.89 | 13.27 | 1.0289 [1.0289, 1.0290] | 1.0286 [1.0285, 1.0287] | 1.0147 [1.0146, 1.0148] (E) | 1.0290 [1.0289, 1.0291] | 0.0007 | 0.02 | above 1% (over E) |
| CAL | 12.89 | 13.40 | 1.0393 [1.0392, 1.0394] | 1.0390 [1.0389, 1.0391] | - | 1.0394 [1.0393, 1.0395] | 0.0010 | 0.05 | control |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.0048 [1.0048, 1.0049] | 1.0048 [1.0047, 1.0049] | 0.0010 | free within 1% |
| G1 | B | 1.0189 [1.0188, 1.0190] | 1.0189 [1.0188, 1.0190] | 0.0007 | above 1% |
| G7 | G1 | 0.9965 [0.9964, 0.9966] | 0.9965 [0.9965, 0.9967] | 0.0010 | free within 1% |
| G7 | F | 0.9968 [0.9967, 0.9969] | 0.9967 [0.9967, 0.9968] | 0.0010 | free within 1% |
| G8 | G7 | 1.0084 [1.0083, 1.0085] | 1.0085 [1.0084, 1.0085] | 0.0010 | free within 1% |
| G9 | G8 | 1.0049 [1.0048, 1.0050] | 1.0049 [1.0048, 1.0050] | 0.0010 | free within 1% |
