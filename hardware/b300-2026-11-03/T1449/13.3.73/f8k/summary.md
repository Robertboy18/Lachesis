# 13.3.73 f8k: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G2 threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G3 threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EP threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=H5 threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=RA threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=ALL threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EW threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G5 threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G6 threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f8k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=8 rounds=512`
- `calibration b_us=156.608 cycles_per_ns=1.85063 tspin_cycles=2898`
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0002 [0.9992, 1.0012], sd per round 0.0114
- calibration (CAL, +1% tail spin): 1.0094 [1.0090, 1.0099]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 162.54 | 162.75 | 1.0012 [1.0008, 1.0016] | 1.0011 [1.0001, 1.0022] | - | 1.0014 [1.0011, 1.0017] | 0.0042 | -0.07 | free within 1% (inc.) |
| G1 | 162.78 | 178.57 | 1.0977 [1.0972, 1.0982] | 1.0976 [1.0964, 1.0989] | E 1.0964 [1.0957, 1.0971] | 1.0979 [1.0973, 1.0984] | 0.0061 | -0.02 | above 1% (over E) (inc.) |
| G2 | 162.78 | 197.86 | 1.2155 [1.2149, 1.2162] | 1.2154 [1.2141, 1.2168] | E 1.2141 [1.2133, 1.2149] | 1.2151 [1.2147, 1.2161] | 0.0074 | 0.06 | above 1% (over E) (inc.) |
| G3 | 163.08 | 204.31 | 1.2509 [1.2502, 1.2516] | 1.2508 [1.2494, 1.2523] | E 1.2494 [1.2486, 1.2502] | 1.2516 [1.2506, 1.2523] | 0.0079 | 0.36 | above 1% (over E) (inc.) |
| EP | 163.25 | 281.86 | 1.9493 [1.9121, 1.9866] | 1.9493 [1.9120, 1.9866] | E 1.9470 [1.9099, 1.9842] | 1.7015 [1.7002, 1.7047] | 0.4288 | 0.27 | above 1% (over E) (inc.) |
| H5 | 163.31 | 163.81 | 1.0043 [1.0039, 1.0048] | 1.0043 [1.0032, 1.0054] | - | 1.0046 [1.0042, 1.0049] | 0.0051 | -0.03 | free within 1% (inc.) |
| RA | 163.17 | 163.34 | 1.0003 [0.9996, 1.0009] | 1.0002 [0.9990, 1.0014] | - | 1.0008 [1.0003, 1.0014] | 0.0079 | -0.02 | free within 1% (inc.) |
| ALL | 162.95 | 180.28 | 1.1053 [1.1048, 1.1058] | 1.1052 [1.1040, 1.1064] | - | 1.1055 [1.1050, 1.1061] | 0.0059 | 0.02 | above 1% (inc.) |
| EW | 162.86 | 162.55 | 0.9980 [0.9971, 0.9990] | 0.9980 [0.9966, 0.9994] | E 0.9969 [0.9958, 0.9979] | 0.9981 [0.9976, 0.9984] | 0.0108 | 0.02 | free within 1% (over E) (inc.) |
| G4 | 162.79 | 166.44 | 1.0245 [1.0240, 1.0250] | 1.0245 [1.0233, 1.0256] | E 1.0233 [1.0227, 1.0239] | 1.0242 [1.0238, 1.0250] | 0.0058 | 0.04 | above 1% (over E) (inc.) |
| G5 | 162.62 | 171.59 | 1.0563 [1.0556, 1.0570] | 1.0562 [1.0550, 1.0575] | - | 1.0558 [1.0553, 1.0564] | 0.0077 | 0.13 | above 1% (inc.) |
| G6 | 162.56 | 162.38 | 1.0001 [0.9992, 1.0009] | 1.0000 [0.9987, 1.0013] | E 0.9989 [0.9980, 0.9998] | 0.9998 [0.9993, 1.0001] | 0.0099 | -0.01 | free within 1% (over E) (inc.) |
| R | 162.55 | 162.48 | 1.0002 [0.9992, 1.0012] | - | - | 1.0001 [0.9998, 1.0003] | 0.0114 | -0.00 | control (inc.) |
| CAL | 162.36 | 163.97 | 1.0094 [1.0090, 1.0099] | 1.0093 [1.0082, 1.0105] | - | 1.0094 [1.0090, 1.0097] | 0.0052 | 0.04 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.0267 [1.0256, 1.0277] | 1.0262 [1.0256, 1.0269] | 0.0123 |
| G4 | G1 | 0.9334 [0.9327, 0.9340] | 0.9331 [0.9323, 0.9340] | 0.0074 |
| G5 | G1 | 0.9623 [0.9616, 0.9631] | 0.9620 [0.9611, 0.9629] | 0.0085 |
| G6 | G4 | 0.9762 [0.9752, 0.9771] | 0.9758 [0.9753, 0.9766] | 0.0112 |
