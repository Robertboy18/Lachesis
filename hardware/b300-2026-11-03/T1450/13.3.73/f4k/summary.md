# 13.3.73 f4k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=A threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=W threads=544 max_threads=640 regs=96 local_bytes=464 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 max_threads=640 regs=96 local_bytes=472 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=400`
- `calibration b_us=123.901 cycles_per_ns=1.78241 spin_cycles=2208 launches_per_sample=31`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0014 [1.0006, 1.0023], sd per round 0.0089
- calibration (CAL, +1% start spin): 1.0096 [1.0086, 1.0106]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 124.90 | 125.02 | 1.0014 [1.0006, 1.0023] | - | - | 1.0010 [1.0003, 1.0020] | 0.0089 | 0.02 | control (inc.) |
| E | 124.73 | 124.66 | 1.0007 [0.9998, 1.0017] | 0.9993 [0.9981, 1.0006] | - | 1.0001 [0.9993, 1.0010] | 0.0097 | -0.03 | free within 1% (over R) (inc.) |
| A | 124.75 | 124.93 | 1.0014 [1.0003, 1.0024] | 1.0000 [0.9986, 1.0014] | 1.0007 [0.9994, 1.0021] (E) | 1.0010 [1.0000, 1.0023] | 0.0107 | -0.02 | free within 1% (over E) (inc.) |
| G1 | 125.55 | 145.22 | 1.1561 [1.1548, 1.1574] | 1.1545 [1.1528, 1.1561] | 1.1554 [1.1536, 1.1571] (E) | 1.1573 [1.1560, 1.1586] | 0.0132 | -0.01 | above 1% (over E) (inc.) |
| W | 126.86 | 386.69 | 3.0456 [3.0416, 3.0496] | 3.0415 [3.0365, 3.0464] | - | 3.0440 [3.0406, 3.0485] | 0.0407 | 0.00 | above 1% (over R) (inc.) |
| G4 | 126.66 | 396.34 | 3.1247 [3.1203, 3.1291] | 3.1204 [3.1153, 3.1255] | 1.0261 [1.0242, 1.0281] (W) | 3.1274 [3.1241, 3.1304] | 0.0446 | -0.01 | above 1% (over W) (inc.) |
| CAL | 125.18 | 126.41 | 1.0096 [1.0086, 1.0106] | 1.0082 [1.0069, 1.0095] | - | 1.0095 [1.0086, 1.0104] | 0.0099 | -0.02 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1546 [1.1529, 1.1564] | 1.1547 [1.1529, 1.1579] | 0.0178 | above 1% |
| G1 | B | 1.1561 [1.1548, 1.1574] | 1.1573 [1.1560, 1.1586] | 0.0132 | above 1% |
| G4 | B | 3.1247 [3.1203, 3.1291] | 3.1274 [3.1241, 3.1304] | 0.0446 | above 1% |
| W | B | 3.0456 [3.0416, 3.0496] | 3.0440 [3.0406, 3.0485] | 0.0407 | above 1% |
| G4 | G1 | 2.7032 [2.6983, 2.7082] | 2.7030 [2.6985, 2.7092] | 0.0502 | above 1% |
