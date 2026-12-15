# 13.3.73 production: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=A threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=W threads=544 max_threads=640 regs=96 local_bytes=464 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 max_threads=640 regs=96 local_bytes=472 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=400`
- `calibration b_us=1314.85 cycles_per_ns=1.5359 spin_cycles=20195 launches_per_sample=3`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0005 [0.9977, 1.0032], sd per round 0.0280
- calibration (CAL, +1% start spin): 1.0074 [1.0047, 1.0101]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 1408.83 | 1407.65 | 1.0005 [0.9977, 1.0032] | - | - | 0.9996 [0.9985, 1.0006] | 0.0280 | -0.01 | control (inc.) |
| E | 1398.97 | 1398.58 | 1.0016 [0.9989, 1.0043] | 1.0018 [0.9983, 1.0053] | - | 0.9975 [0.9966, 0.9987] | 0.0272 | 0.03 | free within 1% (over R) (inc.) |
| A | 1396.33 | 1406.39 | 1.0035 [1.0006, 1.0064] | 1.0038 [0.9997, 1.0079] | 1.0025 [0.9988, 1.0062] (E) | 0.9997 [0.9984, 1.0009] | 0.0299 | -0.02 | free within 1% (over E) (inc.) |
| G1 | 1456.15 | 1661.62 | 1.1472 [1.1436, 1.1508] | 1.1474 [1.1429, 1.1518] | 1.1463 [1.1413, 1.1513] (E) | 1.1533 [1.1487, 1.1576] | 0.0369 | 0.02 | above 1% (over E) (inc.) |
| W | 1509.00 | 4991.35 | 3.3356 [3.3240, 3.3472] | 3.3367 [3.3217, 3.3516] | - | 3.3468 [3.3397, 3.3519] | 0.1181 | -0.04 | above 1% (over R) (inc.) |
| G4 | 1477.71 | 5061.77 | 3.4327 [3.4204, 3.4450] | 3.4339 [3.4180, 3.4498] | 1.0302 [1.0254, 1.0350] (W) | 3.4250 [3.4193, 3.4335] | 0.1251 | 0.01 | above 1% (over W) (inc.) |
| CAL | 1417.96 | 1425.47 | 1.0074 [1.0047, 1.0101] | 1.0077 [1.0037, 1.0117] | - | 1.0094 [1.0085, 1.0107] | 0.0274 | -0.01 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1439 [1.1396, 1.1483] | 1.1514 [1.1445, 1.1559] | 0.0441 | above 1% |
| G1 | B | 1.1472 [1.1436, 1.1508] | 1.1533 [1.1487, 1.1576] | 0.0369 | above 1% |
| G4 | B | 3.4327 [3.4204, 3.4450] | 3.4250 [3.4193, 3.4335] | 0.1251 | above 1% |
| W | B | 3.3356 [3.3240, 3.3472] | 3.3468 [3.3397, 3.3519] | 0.1181 | above 1% |
| G4 | G1 | 2.9965 [2.9800, 3.0129] | 2.9704 [2.9572, 2.9822] | 0.1675 | above 1% |
