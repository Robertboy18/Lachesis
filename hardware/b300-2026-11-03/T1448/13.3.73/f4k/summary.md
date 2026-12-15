# 13.3.73 f4k: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G1 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G2 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G3 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EP regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=H5 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=RA regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=ALL regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=CAL regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f4k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=16 rounds=512`
- `calibration b_us=92.988 cycles_per_ns=1.814 tspin_cycles=1687`
- checks: all ok; clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9996 [0.9993, 0.9998], sd per round 0.0033
- calibration (CAL, +1% tail spin): 1.0091 [1.0088, 1.0094]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 97.70 | 97.91 | 1.0019 [1.0017, 1.0022] | 1.0024 [1.0020, 1.0028] | - | 1.0018 [1.0015, 1.0022] | 0.0033 | -0.07 | free within 1% (inc.) |
| G1 | 97.69 | 107.44 | 1.1005 [1.1001, 1.1009] | 1.1010 [1.1005, 1.1015] | E 1.0983 [1.0979, 1.0988] | 1.1004 [1.0998, 1.1009] | 0.0045 | -0.02 | above 1% (over E) (inc.) |
| G2 | 97.73 | 119.43 | 1.2228 [1.2222, 1.2233] | 1.2233 [1.2226, 1.2240] | E 1.2204 [1.2198, 1.2210] | 1.2226 [1.2220, 1.2233] | 0.0062 | 0.01 | above 1% (over E) (inc.) |
| G3 | 97.73 | 121.13 | 1.2390 [1.2386, 1.2394] | 1.2395 [1.2390, 1.2401] | E 1.2366 [1.2360, 1.2371] | 1.2387 [1.2385, 1.2392] | 0.0045 | 0.05 | above 1% (over E) (inc.) |
| EP | 97.91 | 156.16 | 1.5952 [1.5947, 1.5958] | 1.5959 [1.5952, 1.5966] | E 1.5921 [1.5914, 1.5929] | 1.5955 [1.5949, 1.5960] | 0.0062 | 0.15 | above 1% (over E) (inc.) |
| H5 | 97.97 | 98.90 | 1.0096 [1.0093, 1.0099] | 1.0101 [1.0097, 1.0105] | - | 1.0096 [1.0093, 1.0098] | 0.0034 | 0.02 | straddles 1% (inc.) |
| RA | 97.97 | 97.95 | 0.9996 [0.9994, 0.9999] | 1.0001 [0.9997, 1.0005] | - | 0.9998 [0.9994, 1.0001] | 0.0033 | -0.07 | free within 1% (inc.) |
| ALL | 97.95 | 109.12 | 1.1149 [1.1144, 1.1153] | 1.1154 [1.1149, 1.1159] | - | 1.1149 [1.1143, 1.1153] | 0.0049 | 0.04 | above 1% (inc.) |
| R | 97.84 | 97.82 | 0.9996 [0.9993, 0.9998] | - | - | 0.9998 [0.9995, 1.0001] | 0.0033 | -0.15 | control (inc.) |
| CAL | 97.83 | 98.66 | 1.0091 [1.0088, 1.0094] | 1.0096 [1.0091, 1.0100] | - | 1.0089 [1.0086, 1.0092] | 0.0039 | -0.02 | control (inc.) |
