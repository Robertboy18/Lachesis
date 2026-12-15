# 13.3.73 f4k: 512 rounds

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
- `shape=f4k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=16 rounds=512`
- `calibration b_us=92.706 cycles_per_ns=1.81518 tspin_cycles=1683`
- checks: all ok; clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9996 [0.9992, 1.0000], sd per round 0.0050
- calibration (CAL, +1% tail spin): 1.0091 [1.0088, 1.0095]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 97.30 | 97.49 | 1.0021 [1.0017, 1.0025] | 1.0025 [1.0019, 1.0031] | - | 1.0019 [1.0015, 1.0024] | 0.0048 | 0.03 | free within 1% (inc.) |
| G1 | 97.47 | 107.22 | 1.1001 [1.0996, 1.1007] | 1.1006 [1.0998, 1.1013] | E 1.0979 [1.0971, 1.0986] | 1.1000 [1.0994, 1.1006] | 0.0062 | -0.01 | above 1% (over E) (inc.) |
| G2 | 97.58 | 119.46 | 1.2239 [1.2233, 1.2245] | 1.2244 [1.2235, 1.2252] | E 1.2213 [1.2206, 1.2221] | 1.2239 [1.2232, 1.2247] | 0.0070 | -0.03 | above 1% (over E) (inc.) |
| G3 | 97.75 | 121.27 | 1.2394 [1.2389, 1.2399] | 1.2399 [1.2392, 1.2406] | E 1.2368 [1.2361, 1.2376] | 1.2396 [1.2391, 1.2401] | 0.0056 | 0.02 | above 1% (over E) (inc.) |
| EP | 97.86 | 157.03 | 1.6133 [1.6074, 1.6193] | 1.6140 [1.6080, 1.6200] | E 1.6100 [1.6041, 1.6159] | 1.6012 [1.6006, 1.6017] | 0.0682 | 0.26 | above 1% (over E) (inc.) |
| H5 | 97.98 | 98.78 | 1.0093 [1.0088, 1.0097] | 1.0097 [1.0091, 1.0103] | - | 1.0094 [1.0089, 1.0098] | 0.0049 | 0.05 | straddles 1% (inc.) |
| RA | 97.85 | 97.79 | 0.9995 [0.9991, 1.0000] | 0.9999 [0.9993, 1.0006] | - | 0.9997 [0.9992, 1.0001] | 0.0051 | 0.02 | free within 1% (inc.) |
| ALL | 97.67 | 109.11 | 1.1162 [1.1156, 1.1167] | 1.1167 [1.1159, 1.1174] | - | 1.1164 [1.1157, 1.1169] | 0.0063 | -0.01 | above 1% (inc.) |
| EW | 97.48 | 97.86 | 1.0036 [1.0031, 1.0041] | 1.0040 [1.0034, 1.0047] | E 1.0015 [1.0009, 1.0022] | 1.0036 [1.0029, 1.0039] | 0.0055 | 0.07 | free within 1% (over E) (inc.) |
| G4 | 97.40 | 99.87 | 1.0257 [1.0252, 1.0262] | 1.0261 [1.0254, 1.0268] | E 1.0236 [1.0229, 1.0243] | 1.0256 [1.0250, 1.0262] | 0.0058 | 0.02 | above 1% (over E) (inc.) |
| G5 | 97.21 | 103.34 | 1.0617 [1.0611, 1.0622] | 1.0621 [1.0614, 1.0628] | - | 1.0621 [1.0614, 1.0626] | 0.0062 | -0.06 | above 1% (inc.) |
| G6 | 97.22 | 97.77 | 1.0055 [1.0051, 1.0058] | 1.0059 [1.0053, 1.0065] | E 1.0034 [1.0029, 1.0039] | 1.0056 [1.0052, 1.0060] | 0.0043 | 0.05 | free within 1% (over E) (inc.) |
| R | 97.18 | 97.18 | 0.9996 [0.9992, 1.0000] | - | - | 0.9996 [0.9990, 0.9999] | 0.0050 | -0.02 | control (inc.) |
| CAL | 97.27 | 98.14 | 1.0091 [1.0088, 1.0095] | 1.0096 [1.0090, 1.0101] | - | 1.0091 [1.0085, 1.0094] | 0.0044 | -0.01 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.0220 [1.0214, 1.0227] | 1.0219 [1.0211, 1.0225] | 0.0077 |
| G4 | G1 | 0.9324 [0.9317, 0.9331] | 0.9323 [0.9316, 0.9329] | 0.0076 |
| G5 | G1 | 0.9651 [0.9644, 0.9657] | 0.9653 [0.9647, 0.9664] | 0.0076 |
| G6 | G4 | 0.9803 [0.9797, 0.9809] | 0.9805 [0.9800, 0.9812] | 0.0072 |
