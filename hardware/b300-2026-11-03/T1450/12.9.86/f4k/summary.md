# 12.9.86 f4k: 400 rounds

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
- `calibration b_us=123.374 cycles_per_ns=1.77735 spin_cycles=2193 launches_per_sample=31`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0016 [1.0004, 1.0027], sd per round 0.0116
- calibration (CAL, +1% start spin): 1.0074 [1.0064, 1.0085]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 125.60 | 126.04 | 1.0016 [1.0004, 1.0027] | - | - | 1.0012 [1.0000, 1.0025] | 0.0116 | -0.02 | control (inc.) |
| E | 125.23 | 124.79 | 0.9980 [0.9970, 0.9990] | 0.9966 [0.9950, 0.9981] | - | 0.9979 [0.9972, 0.9990] | 0.0103 | 0.00 | free within 1% (over R) (inc.) |
| A | 125.15 | 124.88 | 0.9979 [0.9969, 0.9989] | 0.9965 [0.9949, 0.9980] | 1.0000 [0.9986, 1.0014] (E) | 0.9981 [0.9973, 0.9990] | 0.0105 | 0.01 | free within 1% (over E) (inc.) |
| G1 | 126.23 | 146.46 | 1.1590 [1.1577, 1.1602] | 1.1573 [1.1555, 1.1591] | 1.1614 [1.1597, 1.1631] (E) | 1.1591 [1.1579, 1.1611] | 0.0130 | 0.06 | above 1% (over E) (inc.) |
| W | 127.46 | 359.54 | 2.8171 [2.8132, 2.8209] | 2.8130 [2.8082, 2.8178] | - | 2.8173 [2.8134, 2.8220] | 0.0388 | -0.17 | above 1% (over R) (inc.) |
| G4 | 127.00 | 368.96 | 2.9003 [2.8960, 2.9045] | 2.8961 [2.8908, 2.9015] | 1.0297 [1.0278, 1.0317] (W) | 2.9000 [2.8957, 2.9044] | 0.0432 | -0.03 | above 1% (over W) (inc.) |
| CAL | 126.40 | 127.26 | 1.0074 [1.0064, 1.0085] | 1.0060 [1.0044, 1.0075] | - | 1.0081 [1.0070, 1.0095] | 0.0106 | -0.10 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1615 [1.1598, 1.1632] | 1.1609 [1.1588, 1.1631] | 0.0172 | above 1% |
| G1 | B | 1.1590 [1.1577, 1.1602] | 1.1591 [1.1579, 1.1611] | 0.0130 | above 1% |
| G4 | B | 2.9003 [2.8960, 2.9045] | 2.9000 [2.8957, 2.9044] | 0.0432 | above 1% |
| W | B | 2.8171 [2.8132, 2.8209] | 2.8173 [2.8134, 2.8220] | 0.0388 | above 1% |
| G4 | G1 | 2.5028 [2.4982, 2.5075] | 2.5029 [2.4974, 2.5063] | 0.0473 | above 1% |
