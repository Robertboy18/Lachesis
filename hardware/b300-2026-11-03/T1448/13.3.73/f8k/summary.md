# 13.3.73 f8k: 512 rounds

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
- `shape=f8k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=8 rounds=512`
- `calibration b_us=156.352 cycles_per_ns=1.81801 tspin_cycles=2843`
- checks: all ok; clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0004 [1.0001, 1.0007], sd per round 0.0034
- calibration (CAL, +1% tail spin): 1.0096 [1.0093, 1.0099]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 165.28 | 165.46 | 1.0013 [1.0010, 1.0016] | 1.0009 [1.0005, 1.0013] | - | 1.0013 [1.0011, 1.0016] | 0.0032 | -0.03 | free within 1% (inc.) |
| G1 | 165.14 | 181.18 | 1.0950 [1.0946, 1.0954] | 1.0946 [1.0941, 1.0951] | E 1.0936 [1.0931, 1.0941] | 1.0950 [1.0944, 1.0956] | 0.0042 | 0.11 | above 1% (over E) (inc.) |
| G2 | 165.10 | 202.21 | 1.2229 [1.2223, 1.2235] | 1.2224 [1.2217, 1.2231] | E 1.2213 [1.2206, 1.2220] | 1.2225 [1.2216, 1.2235] | 0.0068 | 0.02 | above 1% (over E) (inc.) |
| G3 | 165.10 | 207.32 | 1.2530 [1.2525, 1.2534] | 1.2524 [1.2519, 1.2530] | E 1.2513 [1.2507, 1.2519] | 1.2527 [1.2523, 1.2532] | 0.0052 | -0.01 | above 1% (over E) (inc.) |
| EP | 165.12 | 281.23 | 1.6956 [1.6948, 1.6964] | 1.6949 [1.6940, 1.6958] | E 1.6934 [1.6925, 1.6943] | 1.6965 [1.6956, 1.6978] | 0.0090 | -0.05 | above 1% (over E) (inc.) |
| H5 | 165.20 | 166.07 | 1.0050 [1.0047, 1.0053] | 1.0046 [1.0042, 1.0051] | - | 1.0050 [1.0047, 1.0054] | 0.0036 | 0.02 | free within 1% (inc.) |
| RA | 165.47 | 165.52 | 1.0004 [1.0001, 1.0006] | 1.0000 [0.9996, 1.0004] | - | 1.0004 [1.0000, 1.0008] | 0.0033 | -0.00 | free within 1% (inc.) |
| ALL | 165.63 | 182.79 | 1.1025 [1.1021, 1.1029] | 1.1020 [1.1015, 1.1025] | - | 1.1028 [1.1025, 1.1032] | 0.0045 | 0.10 | above 1% (inc.) |
| R | 165.34 | 165.48 | 1.0004 [1.0001, 1.0007] | - | - | 1.0004 [1.0002, 1.0005] | 0.0034 | -0.02 | control (inc.) |
| CAL | 165.24 | 166.87 | 1.0096 [1.0093, 1.0099] | 1.0092 [1.0088, 1.0096] | - | 1.0095 [1.0092, 1.0098] | 0.0034 | -0.02 | control (inc.) |
