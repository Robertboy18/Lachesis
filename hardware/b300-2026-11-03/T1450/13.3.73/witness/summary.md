# 13.3.73 witness: 400 rounds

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
- `calibration b_us=13.3933 cycles_per_ns=1.95123 spin_cycles=261 launches_per_sample=241`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1']
- noise floor (A/A, R over B): 1.0002 [1.0001, 1.0003], sd per round 0.0010
- calibration (CAL, +1% start spin): 1.0303 [1.0302, 1.0304]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 13.40 | 13.40 | 1.0002 [1.0001, 1.0003] | - | - | 1.0001 [1.0001, 1.0002] | 0.0010 | 0.05 | control |
| E | 13.40 | 13.50 | 1.0070 [1.0070, 1.0071] | 1.0068 [1.0067, 1.0069] | - | 1.0070 [1.0069, 1.0071] | 0.0007 | 0.01 | free within 1% (over R) |
| A | 13.40 | 13.54 | 1.0107 [1.0106, 1.0108] | 1.0105 [1.0104, 1.0107] | 1.0037 [1.0036, 1.0038] (E) | 1.0107 [1.0106, 1.0108] | 0.0009 | -0.11 | free within 1% (over E) |
| G1 | 13.40 | 13.61 | 1.0157 [1.0156, 1.0158] | 1.0155 [1.0154, 1.0156] | 1.0086 [1.0085, 1.0087] (E) | 1.0157 [1.0156, 1.0158] | 0.0010 | 0.02 | free within 1% (over E) |
| W | 13.40 | 26.15 | 1.9516 [1.9515, 1.9518] | 1.9512 [1.9510, 1.9514] | - | 1.9516 [1.9514, 1.9518] | 0.0016 | 0.08 | above 1% (over R) |
| G4 | 13.40 | 26.80 | 1.9999 [1.9997, 2.0000] | 1.9994 [1.9992, 1.9997] | 1.0247 [1.0246, 1.0248] (W) | 2.0000 [1.9998, 2.0002] | 0.0018 | 0.03 | above 1% (over W) |
| CAL | 13.40 | 13.80 | 1.0303 [1.0302, 1.0304] | 1.0301 [1.0300, 1.0302] | - | 1.0303 [1.0302, 1.0303] | 0.0009 | 0.02 | control |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.0049 [1.0048, 1.0050] | 1.0049 [1.0047, 1.0051] | 0.0011 | free within 1% |
| G1 | B | 1.0157 [1.0156, 1.0158] | 1.0157 [1.0156, 1.0158] | 0.0010 | above 1% |
| G4 | B | 1.9999 [1.9997, 2.0000] | 2.0000 [1.9998, 2.0002] | 0.0018 | above 1% |
| W | B | 1.9516 [1.9515, 1.9518] | 1.9516 [1.9514, 1.9518] | 0.0016 | above 1% |
| G4 | G1 | 1.9689 [1.9687, 1.9691] | 1.9690 [1.9687, 1.9692] | 0.0022 | above 1% |
