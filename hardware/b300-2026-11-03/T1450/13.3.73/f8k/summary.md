# 13.3.73 f8k: 400 rounds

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
- `calibration b_us=222.456 cycles_per_ns=1.77936 spin_cycles=3958 launches_per_sample=17`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0007 [0.9994, 1.0020], sd per round 0.0134
- calibration (CAL, +1% start spin): 1.0115 [1.0103, 1.0127]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 224.40 | 224.34 | 1.0007 [0.9994, 1.0020] | - | - | 1.0011 [0.9993, 1.0026] | 0.0134 | 0.03 | control (inc.) |
| E | 223.46 | 223.89 | 1.0005 [0.9992, 1.0019] | 1.0000 [0.9981, 1.0019] | - | 0.9998 [0.9985, 1.0014] | 0.0135 | -0.01 | free within 1% (over R) (inc.) |
| A | 223.78 | 223.78 | 0.9996 [0.9983, 1.0010] | 0.9991 [0.9972, 1.0010] | 0.9993 [0.9974, 1.0012] (E) | 0.9995 [0.9980, 1.0012] | 0.0136 | 0.03 | free within 1% (over E) (inc.) |
| G1 | 225.28 | 260.16 | 1.1565 [1.1550, 1.1580] | 1.1559 [1.1537, 1.1581] | 1.1561 [1.1540, 1.1582] (E) | 1.1570 [1.1550, 1.1582] | 0.0155 | -0.04 | above 1% (over E) (inc.) |
| W | 226.90 | 741.14 | 3.2667 [3.2614, 3.2720] | 3.2649 [3.2582, 3.2717] | - | 3.2680 [3.2609, 3.2734] | 0.0543 | 0.02 | above 1% (over R) (inc.) |
| G4 | 227.05 | 761.54 | 3.3514 [3.3457, 3.3571] | 3.3496 [3.3424, 3.3569] | 1.0262 [1.0238, 1.0286] (W) | 3.3513 [3.3444, 3.3604] | 0.0581 | 0.01 | above 1% (over W) (inc.) |
| CAL | 225.03 | 227.40 | 1.0115 [1.0103, 1.0127] | 1.0110 [1.0092, 1.0128] | - | 1.0122 [1.0104, 1.0137] | 0.0124 | -0.01 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1571 [1.1549, 1.1593] | 1.1554 [1.1531, 1.1586] | 0.0222 | above 1% |
| G1 | B | 1.1565 [1.1550, 1.1580] | 1.1570 [1.1550, 1.1582] | 0.0155 | above 1% |
| G4 | B | 3.3514 [3.3457, 3.3571] | 3.3513 [3.3444, 3.3604] | 0.0581 | above 1% |
| W | B | 3.2667 [3.2614, 3.2720] | 3.2680 [3.2609, 3.2734] | 0.0543 | above 1% |
| G4 | G1 | 2.8985 [2.8919, 2.9050] | 2.8983 [2.8924, 2.9077] | 0.0667 | above 1% |
