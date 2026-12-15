# 12.9.86 f4k: 400 rounds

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
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=400`
- `calibration b_us=123.861 cycles_per_ns=1.75527 spin_cycles=2174 launches_per_sample=31`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0000 [0.9992, 1.0008], sd per round 0.0086
- calibration (CAL, +1% start spin): 1.0092 [1.0084, 1.0100]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 131.44 | 131.35 | 1.0000 [0.9992, 1.0008] | - | - | 0.9994 [0.9986, 1.0007] | 0.0086 | -0.05 | control (inc.) |
| E | 131.93 | 131.42 | 0.9965 [0.9956, 0.9973] | 0.9965 [0.9953, 0.9978] | - | 0.9967 [0.9953, 0.9979] | 0.0086 | -0.09 | free within 1% (over R) (inc.) |
| A | 132.34 | 132.01 | 0.9974 [0.9965, 0.9982] | 0.9974 [0.9962, 0.9986] | 1.0010 [0.9997, 1.0022] (E) | 0.9976 [0.9968, 0.9986] | 0.0090 | 0.01 | free within 1% (over E) (inc.) |
| G1 | 132.75 | 151.23 | 1.1393 [1.1384, 1.1402] | 1.1394 [1.1380, 1.1407] | 1.1434 [1.1420, 1.1448] (E) | 1.1395 [1.1381, 1.1403] | 0.0093 | -0.01 | above 1% (over E) (inc.) |
| G7 | 132.74 | 152.22 | 1.1474 [1.1464, 1.1484] | 1.1475 [1.1461, 1.1489] | 1.1515 [1.1501, 1.1529] (E) | 1.1474 [1.1459, 1.1491] | 0.0103 | 0.00 | above 1% (over E) (inc.) |
| F | 132.27 | 150.37 | 1.1370 [1.1360, 1.1380] | 1.1371 [1.1358, 1.1385] | 1.1401 [1.1387, 1.1416] (A) | 1.1370 [1.1355, 1.1384] | 0.0102 | 0.01 | above 1% (over A) (inc.) |
| G8 | 131.83 | 133.32 | 1.0117 [1.0109, 1.0124] | 1.0117 [1.0106, 1.0129] | 1.0153 [1.0142, 1.0165] (E) | 1.0115 [1.0106, 1.0127] | 0.0080 | 0.01 | above 1% (over E) (inc.) |
| G9 | 131.46 | 132.36 | 1.0073 [1.0064, 1.0081] | 1.0073 [1.0061, 1.0085] | 1.0109 [1.0097, 1.0122] (E) | 1.0069 [1.0062, 1.0080] | 0.0086 | -0.01 | straddles 1% (over E) (inc.) |
| CAL | 131.29 | 132.47 | 1.0092 [1.0084, 1.0100] | 1.0093 [1.0081, 1.0105] | - | 1.0092 [1.0077, 1.0100] | 0.0083 | -0.05 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1424 [1.1410, 1.1438] | 1.1419 [1.1402, 1.1434] | 0.0141 | above 1% |
| G1 | B | 1.1393 [1.1384, 1.1402] | 1.1395 [1.1381, 1.1403] | 0.0093 | above 1% |
| G7 | G1 | 1.0072 [1.0060, 1.0083] | 1.0067 [1.0055, 1.0082] | 0.0119 | free within 1% |
| G7 | F | 1.0092 [1.0079, 1.0104] | 1.0094 [1.0078, 1.0109] | 0.0125 | straddles 1% |
| G8 | G7 | 0.8818 [0.8807, 0.8828] | 0.8818 [0.8806, 0.8834] | 0.0107 | free within 1% |
| G9 | G8 | 0.9957 [0.9946, 0.9968] | 0.9956 [0.9941, 0.9976] | 0.0111 | free within 1% |
