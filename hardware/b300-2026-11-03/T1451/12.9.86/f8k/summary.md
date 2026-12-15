# 12.9.86 f8k: 400 rounds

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
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=400`
- `calibration b_us=222.441 cycles_per_ns=1.78356 spin_cycles=3967 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0006 [0.9994, 1.0017], sd per round 0.0118
- calibration (CAL, +1% start spin): 1.0073 [1.0061, 1.0085]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 235.37 | 235.41 | 1.0006 [0.9994, 1.0017] | - | - | 1.0006 [0.9984, 1.0024] | 0.0118 | -0.08 | control (inc.) |
| E | 235.75 | 234.49 | 0.9945 [0.9934, 0.9956] | 0.9940 [0.9925, 0.9956] | - | 0.9943 [0.9928, 0.9953] | 0.0113 | 0.07 | free within 1% (over R) (inc.) |
| A | 236.32 | 234.76 | 0.9933 [0.9921, 0.9944] | 0.9928 [0.9913, 0.9944] | 0.9989 [0.9973, 1.0005] (E) | 0.9932 [0.9918, 0.9944] | 0.0116 | 0.03 | free within 1% (over E) (inc.) |
| G1 | 236.66 | 271.57 | 1.1476 [1.1462, 1.1489] | 1.1471 [1.1452, 1.1490] | 1.1541 [1.1522, 1.1560] (E) | 1.1469 [1.1452, 1.1491] | 0.0137 | 0.03 | above 1% (over E) (inc.) |
| G7 | 236.69 | 274.34 | 1.1593 [1.1579, 1.1606] | 1.1588 [1.1569, 1.1607] | 1.1659 [1.1640, 1.1678] (E) | 1.1598 [1.1570, 1.1617] | 0.0137 | 0.04 | above 1% (over E) (inc.) |
| F | 236.51 | 270.66 | 1.1447 [1.1435, 1.1460] | 1.1442 [1.1425, 1.1460] | 1.1526 [1.1509, 1.1544] (A) | 1.1439 [1.1424, 1.1458] | 0.0129 | -0.02 | above 1% (over A) (inc.) |
| G8 | 235.30 | 236.07 | 1.0030 [1.0019, 1.0041] | 1.0026 [1.0010, 1.0042] | 1.0087 [1.0072, 1.0102] (E) | 1.0037 [1.0021, 1.0054] | 0.0114 | 0.00 | straddles 1% (over E) (inc.) |
| G9 | 235.15 | 234.53 | 0.9981 [0.9969, 0.9992] | 0.9977 [0.9960, 0.9994] | 1.0037 [1.0021, 1.0054] (E) | 0.9976 [0.9964, 0.9997] | 0.0118 | -0.09 | free within 1% (over E) (inc.) |
| CAL | 234.83 | 236.52 | 1.0073 [1.0061, 1.0085] | 1.0069 [1.0053, 1.0085] | - | 1.0069 [1.0055, 1.0090] | 0.0121 | 0.01 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1555 [1.1536, 1.1574] | 1.1549 [1.1532, 1.1568] | 0.0190 | above 1% |
| G1 | B | 1.1476 [1.1462, 1.1489] | 1.1469 [1.1452, 1.1491] | 0.0137 | above 1% |
| G7 | G1 | 1.0103 [1.0087, 1.0120] | 1.0089 [1.0068, 1.0120] | 0.0170 | straddles 1% |
| G7 | F | 1.0129 [1.0112, 1.0146] | 1.0142 [1.0122, 1.0158] | 0.0173 | above 1% |
| G8 | G7 | 0.8653 [0.8639, 0.8667] | 0.8660 [0.8632, 0.8678] | 0.0141 | free within 1% |
| G9 | G8 | 0.9952 [0.9936, 0.9968] | 0.9955 [0.9929, 0.9972] | 0.0165 | free within 1% |
