# 12.9.86 production: 400 rounds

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
- `calibration b_us=1317 cycles_per_ns=1.4604 spin_cycles=19234 launches_per_sample=3`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0016 [0.9987, 1.0045], sd per round 0.0298
- calibration (CAL, +1% start spin): 1.0047 [1.0023, 1.0072]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 1447.13 | 1450.54 | 1.0016 [0.9987, 1.0045] | - | - | 1.0006 [0.9993, 1.0016] | 0.0298 | 0.04 | control (inc.) |
| E | 1440.13 | 1438.09 | 0.9998 [0.9970, 1.0025] | 0.9988 [0.9954, 1.0023] | - | 0.9954 [0.9943, 0.9967] | 0.0278 | 0.02 | free within 1% (over R) (inc.) |
| A | 1442.81 | 1441.43 | 0.9962 [0.9934, 0.9989] | 0.9955 [0.9915, 0.9995] | 0.9970 [0.9936, 1.0004] (E) | 0.9948 [0.9937, 0.9965] | 0.0278 | -0.06 | free within 1% (over E) (inc.) |
| G1 | 1502.01 | 1695.31 | 1.1383 [1.1352, 1.1414] | 1.1374 [1.1332, 1.1416] | 1.1396 [1.1350, 1.1441] (E) | 1.1382 [1.1352, 1.1432] | 0.0315 | -0.00 | above 1% (over E) (inc.) |
| W | 1540.42 | 4644.01 | 3.0305 [3.0212, 3.0397] | 3.0282 [3.0156, 3.0409] | - | 3.0412 [3.0353, 3.0459] | 0.0939 | 0.01 | above 1% (over R) (inc.) |
| G4 | 1521.43 | 4760.39 | 3.1435 [3.1332, 3.1538] | 3.1415 [3.1272, 3.1558] | 1.0381 [1.0339, 1.0423] (W) | 3.1415 [3.1347, 3.1492] | 0.1046 | 0.02 | above 1% (over W) (inc.) |
| CAL | 1458.77 | 1466.30 | 1.0047 [1.0023, 1.0072] | 1.0040 [1.0003, 1.0077] | - | 1.0072 [1.0061, 1.0084] | 0.0248 | 0.06 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1435 [1.1394, 1.1476] | 1.1437 [1.1387, 1.1493] | 0.0420 | above 1% |
| G1 | B | 1.1383 [1.1352, 1.1414] | 1.1382 [1.1352, 1.1432] | 0.0315 | above 1% |
| G4 | B | 3.1435 [3.1332, 3.1538] | 3.1415 [3.1347, 3.1492] | 0.1046 | above 1% |
| W | B | 3.0305 [3.0212, 3.0397] | 3.0412 [3.0353, 3.0459] | 0.0939 | above 1% |
| G4 | G1 | 2.7639 [2.7513, 2.7765] | 2.7591 [2.7477, 2.7736] | 0.1280 | above 1% |
