# 13.3.73 production: 400 rounds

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
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=400`
- `calibration b_us=1323.85 cycles_per_ns=1.39491 spin_cycles=18467 launches_per_sample=3`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9998 [0.9989, 1.0007], sd per round 0.0092
- calibration (CAL, +1% start spin): 1.0098 [1.0089, 1.0108]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 1622.64 | 1623.89 | 0.9998 [0.9989, 1.0007] | - | - | 0.9998 [0.9991, 1.0007] | 0.0092 | 0.04 | control (inc.) |
| E | 1630.65 | 1627.85 | 0.9987 [0.9978, 0.9996] | 0.9989 [0.9976, 1.0002] | - | 0.9993 [0.9981, 1.0001] | 0.0093 | -0.02 | free within 1% (over R) (inc.) |
| A | 1645.54 | 1642.36 | 0.9985 [0.9976, 0.9995] | 0.9988 [0.9975, 1.0000] | 0.9999 [0.9986, 1.0012] (E) | 0.9982 [0.9973, 0.9998] | 0.0096 | 0.01 | free within 1% (over E) (inc.) |
| G1 | 1651.38 | 1829.98 | 1.1097 [1.1087, 1.1106] | 1.1099 [1.1086, 1.1113] | 1.1112 [1.1098, 1.1126] (E) | 1.1095 [1.1083, 1.1107] | 0.0097 | -0.08 | above 1% (over E) (inc.) |
| G7 | 1648.32 | 1840.61 | 1.1178 [1.1168, 1.1188] | 1.1181 [1.1167, 1.1195] | 1.1194 [1.1179, 1.1209] (E) | 1.1179 [1.1170, 1.1191] | 0.0105 | -0.03 | above 1% (over E) (inc.) |
| F | 1635.78 | 1804.06 | 1.1036 [1.1026, 1.1046] | 1.1039 [1.1025, 1.1053] | 1.1054 [1.1039, 1.1068] (A) | 1.1034 [1.1024, 1.1042] | 0.0099 | 0.12 | above 1% (over A) (inc.) |
| G8 | 1623.54 | 1637.71 | 1.0080 [1.0071, 1.0089] | 1.0083 [1.0069, 1.0096] | 1.0094 [1.0081, 1.0107] (E) | 1.0080 [1.0071, 1.0089] | 0.0091 | -0.06 | straddles 1% (over E) (inc.) |
| G9 | 1620.27 | 1628.69 | 1.0040 [1.0032, 1.0049] | 1.0043 [1.0030, 1.0056] | 1.0055 [1.0042, 1.0067] (E) | 1.0039 [1.0028, 1.0046] | 0.0087 | 0.02 | free within 1% (over E) (inc.) |
| CAL | 1621.45 | 1638.01 | 1.0098 [1.0089, 1.0108] | 1.0101 [1.0088, 1.0114] | - | 1.0092 [1.0080, 1.0106] | 0.0094 | -0.03 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1114 [1.1100, 1.1129] | 1.1113 [1.1100, 1.1131] | 0.0147 | above 1% |
| G1 | B | 1.1097 [1.1087, 1.1106] | 1.1095 [1.1083, 1.1107] | 0.0097 | above 1% |
| G7 | G1 | 1.0074 [1.0063, 1.0086] | 1.0079 [1.0066, 1.0092] | 0.0118 | free within 1% |
| G7 | F | 1.0129 [1.0118, 1.0141] | 1.0125 [1.0113, 1.0135] | 0.0120 | above 1% |
| G8 | G7 | 0.9018 [0.9006, 0.9030] | 0.9020 [0.9004, 0.9038] | 0.0122 | free within 1% |
| G9 | G8 | 0.9962 [0.9949, 0.9974] | 0.9954 [0.9940, 0.9964] | 0.0127 | free within 1% |
