# 12.9.86 witness: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=A threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=W threads=544 max_threads=640 regs=96 local_bytes=464 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 max_threads=640 regs=96 local_bytes=472 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=400`
- `calibration b_us=13.187 cycles_per_ns=1.95272 spin_cycles=258 launches_per_sample=237`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1']
- noise floor (A/A, R over B): 1.0001 [1.0000, 1.0001], sd per round 0.0008
- calibration (CAL, +1% start spin): 1.0553 [1.0552, 1.0554]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 13.18 | 13.18 | 1.0001 [1.0000, 1.0001] | - | - | 1.0001 [1.0000, 1.0001] | 0.0008 | -0.02 | control |
| E | 13.18 | 13.44 | 1.0192 [1.0192, 1.0193] | 1.0192 [1.0191, 1.0193] | - | 1.0192 [1.0192, 1.0193] | 0.0007 | 0.00 | above 1% (over R) |
| A | 13.18 | 13.44 | 1.0193 [1.0192, 1.0193] | 1.0192 [1.0191, 1.0193] | 1.0000 [0.9999, 1.0001] (E) | 1.0192 [1.0192, 1.0193] | 0.0008 | -0.02 | free within 1% (over E) |
| G1 | 13.18 | 13.56 | 1.0285 [1.0285, 1.0286] | 1.0285 [1.0284, 1.0286] | 1.0091 [1.0090, 1.0092] (E) | 1.0286 [1.0285, 1.0286] | 0.0008 | -0.17 | free within 1% (over E) |
| W | 13.18 | 25.25 | 1.9153 [1.9151, 1.9154] | 1.9152 [1.9150, 1.9154] | - | 1.9152 [1.9150, 1.9154] | 0.0016 | 0.07 | above 1% (over R) |
| G4 | 13.18 | 26.20 | 1.9871 [1.9869, 1.9873] | 1.9870 [1.9867, 1.9872] | 1.0375 [1.0374, 1.0376] (W) | 1.9871 [1.9868, 1.9874] | 0.0021 | -0.01 | above 1% (over W) |
| CAL | 13.18 | 13.91 | 1.0553 [1.0552, 1.0554] | 1.0553 [1.0552, 1.0554] | - | 1.0553 [1.0553, 1.0554] | 0.0008 | 0.10 | control |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.0091 [1.0090, 1.0092] | 1.0091 [1.0090, 1.0092] | 0.0012 | free within 1% |
| G1 | B | 1.0285 [1.0285, 1.0286] | 1.0286 [1.0285, 1.0286] | 0.0008 | above 1% |
| G4 | B | 1.9871 [1.9869, 1.9873] | 1.9871 [1.9868, 1.9874] | 0.0021 | above 1% |
| W | B | 1.9153 [1.9151, 1.9154] | 1.9152 [1.9150, 1.9154] | 0.0016 | above 1% |
| G4 | G1 | 1.9320 [1.9317, 1.9323] | 1.9319 [1.9316, 1.9323] | 0.0028 | above 1% |
