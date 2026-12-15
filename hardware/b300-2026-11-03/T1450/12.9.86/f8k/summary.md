# 12.9.86 f8k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=A threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 max_threads=512 regs=128 local_bytes=16 footprint=233472 per_sm=233472`
- `arm=W threads=544 max_threads=640 regs=96 local_bytes=464 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 max_threads=640 regs=96 local_bytes=472 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=400`
- `calibration b_us=220.903 cycles_per_ns=1.75521 spin_cycles=3877 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0002 [0.9989, 1.0014], sd per round 0.0129
- calibration (CAL, +1% start spin): 1.0090 [1.0078, 1.0103]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 226.06 | 225.81 | 1.0002 [0.9989, 1.0014] | - | - | 0.9999 [0.9986, 1.0013] | 0.0129 | -0.01 | control (inc.) |
| E | 225.03 | 224.51 | 0.9968 [0.9955, 0.9981] | 0.9968 [0.9951, 0.9985] | - | 0.9958 [0.9946, 0.9971] | 0.0133 | 0.04 | free within 1% (over R) (inc.) |
| A | 224.91 | 224.25 | 0.9966 [0.9953, 0.9979] | 0.9966 [0.9948, 0.9984] | 1.0000 [0.9982, 1.0017] (E) | 0.9964 [0.9945, 0.9982] | 0.0134 | -0.01 | free within 1% (over E) (inc.) |
| G1 | 226.78 | 262.63 | 1.1580 [1.1564, 1.1596] | 1.1580 [1.1559, 1.1601] | 1.1619 [1.1597, 1.1641] (E) | 1.1573 [1.1558, 1.1594] | 0.0166 | 0.07 | above 1% (over E) (inc.) |
| W | 228.78 | 684.79 | 2.9917 [2.9871, 2.9964] | 2.9917 [2.9857, 2.9977] | - | 2.9898 [2.9843, 2.9957] | 0.0472 | -0.00 | above 1% (over R) (inc.) |
| G4 | 228.12 | 703.36 | 3.0806 [3.0753, 3.0859] | 3.0806 [3.0740, 3.0872] | 1.0299 [1.0277, 1.0322] (W) | 3.0797 [3.0739, 3.0870] | 0.0536 | 0.04 | above 1% (over W) (inc.) |
| CAL | 226.76 | 228.57 | 1.0090 [1.0078, 1.0103] | 1.0090 [1.0072, 1.0108] | - | 1.0094 [1.0079, 1.0115] | 0.0127 | -0.00 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1621 [1.1600, 1.1643] | 1.1627 [1.1608, 1.1657] | 0.0219 | above 1% |
| G1 | B | 1.1580 [1.1564, 1.1596] | 1.1573 [1.1558, 1.1594] | 0.0166 | above 1% |
| G4 | B | 3.0806 [3.0753, 3.0859] | 3.0797 [3.0739, 3.0870] | 0.0536 | above 1% |
| W | B | 2.9917 [2.9871, 2.9964] | 2.9898 [2.9843, 2.9957] | 0.0472 | above 1% |
| G4 | G1 | 2.6609 [2.6549, 2.6668] | 2.6640 [2.6552, 2.6712] | 0.0609 | above 1% |
