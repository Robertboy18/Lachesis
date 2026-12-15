# 13.3.73 f4k: 400 rounds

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
- `calibration b_us=123.631 cycles_per_ns=1.7639 spin_cycles=2181 launches_per_sample=31`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0007 [0.9998, 1.0015], sd per round 0.0087
- calibration (CAL, +1% start spin): 1.0097 [1.0089, 1.0106]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 131.35 | 131.38 | 1.0007 [0.9998, 1.0015] | - | - | 1.0010 [0.9995, 1.0024] | 0.0087 | -0.08 | control (inc.) |
| E | 131.94 | 131.87 | 1.0000 [0.9992, 1.0008] | 0.9994 [0.9982, 1.0006] | - | 0.9996 [0.9985, 1.0008] | 0.0084 | -0.01 | free within 1% (over R) (inc.) |
| A | 132.39 | 132.41 | 1.0005 [0.9997, 1.0013] | 1.0000 [0.9987, 1.0012] | 1.0006 [0.9995, 1.0018] (E) | 1.0005 [0.9995, 1.0017] | 0.0082 | -0.06 | free within 1% (over E) (inc.) |
| G1 | 132.63 | 150.96 | 1.1392 [1.1382, 1.1401] | 1.1385 [1.1372, 1.1398] | 1.1393 [1.1380, 1.1406] (E) | 1.1392 [1.1381, 1.1402] | 0.0096 | 0.02 | above 1% (over E) (inc.) |
| G7 | 132.57 | 151.82 | 1.1458 [1.1448, 1.1467] | 1.1451 [1.1437, 1.1465] | 1.1459 [1.1445, 1.1472] (E) | 1.1459 [1.1446, 1.1470] | 0.0093 | 0.04 | above 1% (over E) (inc.) |
| F | 132.22 | 149.86 | 1.1331 [1.1322, 1.1341] | 1.1325 [1.1311, 1.1338] | 1.1326 [1.1313, 1.1339] (A) | 1.1339 [1.1323, 1.1351] | 0.0096 | 0.06 | above 1% (over A) (inc.) |
| G8 | 131.79 | 133.47 | 1.0133 [1.0124, 1.0142] | 1.0127 [1.0115, 1.0139] | 1.0134 [1.0122, 1.0146] (E) | 1.0134 [1.0125, 1.0146] | 0.0090 | 0.05 | above 1% (over E) (inc.) |
| G9 | 131.40 | 132.71 | 1.0097 [1.0089, 1.0105] | 1.0091 [1.0079, 1.0103] | 1.0098 [1.0086, 1.0110] (E) | 1.0097 [1.0087, 1.0106] | 0.0080 | 0.04 | straddles 1% (over E) (inc.) |
| CAL | 131.26 | 132.61 | 1.0097 [1.0089, 1.0106] | 1.0091 [1.0079, 1.0103] | - | 1.0097 [1.0086, 1.0107] | 0.0086 | 0.03 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1386 [1.1373, 1.1399] | 1.1382 [1.1368, 1.1404] | 0.0131 | above 1% |
| G1 | B | 1.1392 [1.1382, 1.1401] | 1.1392 [1.1381, 1.1402] | 0.0096 | above 1% |
| G7 | G1 | 1.0059 [1.0047, 1.0070] | 1.0057 [1.0042, 1.0066] | 0.0117 | free within 1% |
| G7 | F | 1.0112 [1.0101, 1.0124] | 1.0108 [1.0093, 1.0124] | 0.0120 | above 1% |
| G8 | G7 | 0.8845 [0.8834, 0.8855] | 0.8843 [0.8829, 0.8860] | 0.0107 | free within 1% |
| G9 | G8 | 0.9965 [0.9953, 0.9977] | 0.9964 [0.9952, 0.9974] | 0.0120 | free within 1% |
