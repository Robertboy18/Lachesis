# 12.9.86 f4k: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G1 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G2 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G3 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EP regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=H5 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=RA regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=ALL regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=CAL regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f4k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=16 rounds=512`
- `calibration b_us=93.352 cycles_per_ns=1.80671 tspin_cycles=1687`
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9998 [0.9995, 1.0001], sd per round 0.0031
- calibration (CAL, +1% tail spin): 1.0092 [1.0089, 1.0095]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 98.32 | 98.45 | 1.0018 [1.0015, 1.0021] | 1.0021 [1.0016, 1.0025] | - | 1.0018 [1.0015, 1.0022] | 0.0035 | -0.01 | free within 1% (inc.) |
| G1 | 98.29 | 107.40 | 1.0929 [1.0925, 1.0933] | 1.0932 [1.0927, 1.0936] | E 1.0909 [1.0904, 1.0914] | 1.0926 [1.0922, 1.0932] | 0.0046 | -0.01 | above 1% (over E) (inc.) |
| G2 | 98.33 | 119.44 | 1.2149 [1.2144, 1.2154] | 1.2152 [1.2146, 1.2158] | E 1.2127 [1.2121, 1.2134] | 1.2149 [1.2145, 1.2155] | 0.0060 | -0.08 | above 1% (over E) (inc.) |
| G3 | 98.34 | 120.63 | 1.2265 [1.2260, 1.2269] | 1.2268 [1.2262, 1.2273] | E 1.2243 [1.2237, 1.2248] | 1.2263 [1.2260, 1.2265] | 0.0052 | -0.01 | above 1% (over E) (inc.) |
| EP | 98.46 | 157.44 | 1.6000 [1.5995, 1.6005] | 1.6004 [1.5997, 1.6010] | E 1.5971 [1.5964, 1.5978] | 1.5997 [1.5992, 1.6003] | 0.0059 | 0.04 | above 1% (over E) (inc.) |
| H5 | 98.60 | 99.83 | 1.0122 [1.0119, 1.0125] | 1.0124 [1.0120, 1.0128] | - | 1.0122 [1.0120, 1.0125] | 0.0032 | 0.07 | above 1% (inc.) |
| RA | 98.63 | 98.53 | 0.9990 [0.9986, 0.9993] | 0.9992 [0.9988, 0.9996] | - | 0.9990 [0.9987, 0.9994] | 0.0038 | -0.00 | free within 1% (inc.) |
| ALL | 98.58 | 109.04 | 1.1061 [1.1056, 1.1065] | 1.1063 [1.1058, 1.1069] | - | 1.1063 [1.1058, 1.1068] | 0.0052 | 0.07 | above 1% (inc.) |
| R | 98.48 | 98.45 | 0.9998 [0.9995, 1.0001] | - | - | 0.9998 [0.9994, 1.0001] | 0.0031 | 0.04 | control (inc.) |
| CAL | 98.36 | 99.33 | 1.0092 [1.0089, 1.0095] | 1.0094 [1.0090, 1.0098] | - | 1.0091 [1.0087, 1.0093] | 0.0034 | -0.01 | control (inc.) |
