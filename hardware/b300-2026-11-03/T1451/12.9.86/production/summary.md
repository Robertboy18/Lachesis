# 12.9.86 production: 400 rounds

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
- `calibration b_us=1329.24 cycles_per_ns=1.44399 spin_cycles=19194 launches_per_sample=3`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0006 [0.9996, 1.0017], sd per round 0.0108
- calibration (CAL, +1% start spin): 1.0084 [1.0074, 1.0094]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 1626.36 | 1627.77 | 1.0006 [0.9996, 1.0017] | - | - | 1.0009 [0.9999, 1.0019] | 0.0108 | 0.02 | control (inc.) |
| E | 1632.15 | 1621.99 | 0.9940 [0.9930, 0.9949] | 0.9935 [0.9920, 0.9949] | - | 0.9942 [0.9928, 0.9954] | 0.0099 | 0.04 | free within 1% (over R) (inc.) |
| A | 1641.26 | 1625.49 | 0.9925 [0.9915, 0.9935] | 0.9920 [0.9905, 0.9935] | 0.9986 [0.9972, 1.0001] (E) | 0.9934 [0.9918, 0.9944] | 0.0105 | 0.02 | free within 1% (over E) (inc.) |
| G1 | 1651.15 | 1822.14 | 1.1060 [1.1049, 1.1071] | 1.1054 [1.1037, 1.1070] | 1.1128 [1.1112, 1.1144] (E) | 1.1069 [1.1052, 1.1080] | 0.0112 | -0.05 | above 1% (over E) (inc.) |
| G7 | 1649.40 | 1836.78 | 1.1146 [1.1135, 1.1156] | 1.1140 [1.1124, 1.1156] | 1.1214 [1.1199, 1.1230] (E) | 1.1146 [1.1128, 1.1160] | 0.0108 | 0.07 | above 1% (over E) (inc.) |
| F | 1634.78 | 1802.11 | 1.1021 [1.1010, 1.1033] | 1.1016 [1.0999, 1.1032] | 1.1106 [1.1089, 1.1122] (A) | 1.1028 [1.1020, 1.1037] | 0.0115 | -0.02 | above 1% (over A) (inc.) |
| G8 | 1627.37 | 1636.61 | 1.0058 [1.0049, 1.0067] | 1.0053 [1.0038, 1.0067] | 1.0120 [1.0107, 1.0133] (E) | 1.0056 [1.0044, 1.0064] | 0.0095 | 0.03 | above 1% (over E) (inc.) |
| G9 | 1623.34 | 1627.87 | 1.0019 [1.0010, 1.0029] | 1.0014 [0.9999, 1.0029] | 1.0081 [1.0068, 1.0094] (E) | 1.0017 [1.0007, 1.0030] | 0.0098 | -0.05 | free within 1% (over E) (inc.) |
| CAL | 1624.13 | 1638.37 | 1.0084 [1.0074, 1.0094] | 1.0078 [1.0063, 1.0094] | - | 1.0086 [1.0077, 1.0096] | 0.0101 | -0.02 | control (inc.) |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.1144 [1.1128, 1.1161] | 1.1149 [1.1128, 1.1168] | 0.0167 | above 1% |
| G1 | B | 1.1060 [1.1049, 1.1071] | 1.1069 [1.1052, 1.1080] | 0.0112 | above 1% |
| G7 | G1 | 1.0079 [1.0066, 1.0092] | 1.0078 [1.0067, 1.0094] | 0.0133 | free within 1% |
| G7 | F | 1.0114 [1.0100, 1.0127] | 1.0111 [1.0092, 1.0129] | 0.0138 | above 1% |
| G8 | G7 | 0.9025 [0.9013, 0.9037] | 0.9022 [0.9009, 0.9041] | 0.0125 | free within 1% |
| G9 | G8 | 0.9962 [0.9949, 0.9975] | 0.9968 [0.9937, 0.9985] | 0.0134 | free within 1% |
