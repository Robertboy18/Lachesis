# 12.9.86 f8k: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=E threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G1 threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G2 threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G3 threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EP threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=H5 threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=RA threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=ALL threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=EW threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G4 threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G5 threads=544 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=G6 threads=544 regs=60 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=R threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 regs=62 local_bytes=0 footprint=233472 per_sm=233472`
- `shape=f8k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=8 rounds=512`
- `calibration b_us=158.716 cycles_per_ns=1.83812 tspin_cycles=2917`
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0000 [0.9996, 1.0004], sd per round 0.0044
- calibration (CAL, +1% tail spin): 1.0086 [1.0081, 1.0091]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 156.20 | 156.59 | 1.0019 [1.0015, 1.0022] | 1.0019 [1.0014, 1.0024] | - | 1.0017 [1.0015, 1.0020] | 0.0042 | -0.06 | free within 1% (inc.) |
| G1 | 156.33 | 171.75 | 1.0982 [1.0978, 1.0987] | 1.0983 [1.0977, 1.0989] | E 1.0962 [1.0956, 1.0968] | 1.0982 [1.0979, 1.0986] | 0.0056 | 0.00 | above 1% (over E) (inc.) |
| G2 | 156.35 | 190.70 | 1.2196 [1.2189, 1.2204] | 1.2196 [1.2188, 1.2205] | E 1.2173 [1.2165, 1.2182] | 1.2200 [1.2196, 1.2208] | 0.0087 | 0.04 | above 1% (over E) (inc.) |
| G3 | 156.34 | 191.67 | 1.2277 [1.2269, 1.2284] | 1.2277 [1.2268, 1.2286] | E 1.2254 [1.2245, 1.2262] | 1.2266 [1.2261, 1.2270] | 0.0083 | -0.01 | above 1% (over E) (inc.) |
| EP | 156.19 | 366.01 | 2.6523 [2.5691, 2.7355] | 2.6521 [2.5690, 2.7353] | E 2.6475 [2.5644, 2.7306] | 2.3146 [1.9361, 3.5277] | 0.9582 | 0.14 | above 1% (over E) (inc.) |
| H5 | 156.33 | 157.18 | 1.0061 [1.0057, 1.0065] | 1.0061 [1.0056, 1.0067] | - | 1.0061 [1.0055, 1.0064] | 0.0044 | 0.03 | free within 1% (inc.) |
| RA | 156.18 | 156.46 | 1.0018 [1.0014, 1.0021] | 1.0018 [1.0013, 1.0023] | - | 1.0018 [1.0016, 1.0022] | 0.0043 | 0.01 | free within 1% (inc.) |
| ALL | 156.17 | 172.81 | 1.1057 [1.1053, 1.1061] | 1.1057 [1.1052, 1.1063] | - | 1.1062 [1.1054, 1.1065] | 0.0049 | -0.01 | above 1% (inc.) |
| EW | 156.15 | 156.18 | 1.0003 [0.9999, 1.0007] | 1.0003 [0.9997, 1.0009] | E 0.9984 [0.9979, 0.9990] | 1.0001 [0.9999, 1.0005] | 0.0050 | 0.03 | free within 1% (over E) (inc.) |
| G4 | 156.16 | 161.43 | 1.0328 [1.0324, 1.0333] | 1.0329 [1.0323, 1.0335] | E 1.0309 [1.0303, 1.0315] | 1.0329 [1.0326, 1.0332] | 0.0052 | 0.00 | above 1% (over E) (inc.) |
| G5 | 156.16 | 168.41 | 1.0774 [1.0768, 1.0781] | 1.0775 [1.0767, 1.0782] | - | 1.0772 [1.0768, 1.0780] | 0.0070 | -0.06 | above 1% (inc.) |
| G6 | 156.16 | 156.44 | 1.0020 [1.0016, 1.0024] | 1.0021 [1.0015, 1.0026] | E 1.0002 [0.9996, 1.0007] | 1.0019 [1.0017, 1.0026] | 0.0046 | 0.02 | free within 1% (over E) (inc.) |
| R | 156.19 | 156.18 | 1.0000 [0.9996, 1.0004] | - | - | 1.0000 [0.9997, 1.0002] | 0.0044 | 0.02 | control (inc.) |
| CAL | 156.16 | 157.45 | 1.0086 [1.0081, 1.0091] | 1.0086 [1.0080, 1.0092] | - | 1.0083 [1.0082, 1.0085] | 0.0055 | -0.04 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.0326 [1.0319, 1.0332] | 1.0322 [1.0317, 1.0328] | 0.0075 |
| G4 | G1 | 0.9405 [0.9399, 0.9411] | 0.9403 [0.9397, 0.9409] | 0.0067 |
| G5 | G1 | 0.9811 [0.9804, 0.9818] | 0.9810 [0.9802, 0.9816] | 0.0081 |
| G6 | G4 | 0.9702 [0.9696, 0.9708] | 0.9702 [0.9697, 0.9709] | 0.0066 |
