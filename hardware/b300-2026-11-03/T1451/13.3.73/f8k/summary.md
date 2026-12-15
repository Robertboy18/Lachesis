# 13.3.73 f8k: 400 rounds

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
- `calibration b_us=221.147 cycles_per_ns=1.76132 spin_cycles=3895 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0007 [0.9996, 1.0018], sd per round 0.0113
- calibration (CAL, +1% start spin): 1.0109 [1.0097, 1.0120]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 235.04 | 235.37 | 1.0007 [0.9996, 1.0018] | - | - | 1.0013 [0.9994, 1.0028] | 0.0113 | -0.07 | control (inc.) |
| E | 235.61 | 235.41 | 0.9988 [0.9977, 0.9999] | 0.9983 [0.9967, 0.9999] | - | 0.9984 [0.9974, 0.9998] | 0.0111 | 0.00 | free within 1% (over R) (inc.) |
| A | 236.08 | 236.06 | 0.9997 [0.9986, 1.0007] | 0.9991 [0.9976, 1.0007] | 1.0010 [0.9995, 1.0025] (E) | 0.9996 [0.9981, 1.0010] | 0.0107 | -0.05 | free within 1% (over E) (inc.) |
| G1 | 236.83 | 270.81 | 1.1441 [1.1428, 1.1454] | 1.1435 [1.1416, 1.1454] | 1.1456 [1.1438, 1.1475] (E) | 1.1440 [1.1426, 1.1455] | 0.0132 | 0.17 | above 1% (over E) (inc.) |
| G7 | 236.73 | 272.83 | 1.1537 [1.1524, 1.1550] | 1.1530 [1.1512, 1.1549] | 1.1552 [1.1533, 1.1570] (E) | 1.1529 [1.1516, 1.1549] | 0.0132 | 0.11 | above 1% (over E) (inc.) |
| F | 235.89 | 269.04 | 1.1397 [1.1384, 1.1410] | 1.1390 [1.1372, 1.1409] | 1.1402 [1.1384, 1.1419] (A) | 1.1403 [1.1390, 1.1416] | 0.0132 | 0.01 | above 1% (over A) (inc.) |
| G8 | 235.34 | 237.17 | 1.0081 [1.0070, 1.0092] | 1.0075 [1.0061, 1.0090] | 1.0094 [1.0079, 1.0109] (E) | 1.0077 [1.0066, 1.0097] | 0.0107 | 0.01 | straddles 1% (over E) (inc.) |
| G9 | 234.87 | 235.14 | 1.0023 [1.0011, 1.0035] | 1.0018 [1.0001, 1.0034] | 1.0036 [1.0021, 1.0051] (E) | 1.0020 [1.0003, 1.0035] | 0.0119 | -0.04 | free within 1% (over E) (inc.) |
| CAL | 234.86 | 237.64 | 1.0109 [1.0097, 1.0120] | 1.0103 [1.0087, 1.0119] | - | 1.0112 [1.0097, 1.0126] | 0.0116 | -0.06 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1446 [1.1429, 1.1464] | 1.1443 [1.1425, 1.1474] | 0.0177 | above 1% |
| G1 | B | 1.1441 [1.1428, 1.1454] | 1.1440 [1.1426, 1.1455] | 0.0132 | above 1% |
| G7 | G1 | 1.0085 [1.0069, 1.0100] | 1.0091 [1.0062, 1.0113] | 0.0156 | free within 1% |
| G7 | F | 1.0124 [1.0108, 1.0141] | 1.0135 [1.0111, 1.0151] | 0.0167 | above 1% |
| G8 | G7 | 0.8739 [0.8726, 0.8753] | 0.8743 [0.8723, 0.8762] | 0.0138 | free within 1% |
| G9 | G8 | 0.9944 [0.9928, 0.9959] | 0.9940 [0.9925, 0.9960] | 0.0162 | free within 1% |
