# 12.9.86 f8k: 512 rounds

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
- `shape=f8k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=8 rounds=512`
- `calibration b_us=157.052 cycles_per_ns=1.82385 tspin_cycles=2864`
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0007 [1.0004, 1.0011], sd per round 0.0042
- calibration (CAL, +1% tail spin): 1.0091 [1.0087, 1.0094]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 166.77 | 166.93 | 1.0008 [1.0004, 1.0011] | 1.0000 [0.9995, 1.0005] | - | 1.0008 [1.0005, 1.0011] | 0.0038 | 0.01 | free within 1% (inc.) |
| G1 | 166.62 | 180.35 | 1.0837 [1.0833, 1.0841] | 1.0829 [1.0824, 1.0835] | E 1.0829 [1.0824, 1.0834] | 1.0839 [1.0832, 1.0843] | 0.0048 | -0.01 | above 1% (over E) (inc.) |
| G2 | 166.02 | 202.04 | 1.2152 [1.2146, 1.2158] | 1.2143 [1.2136, 1.2151] | E 1.2143 [1.2136, 1.2150] | 1.2150 [1.2146, 1.2157] | 0.0069 | -0.04 | above 1% (over E) (inc.) |
| G3 | 166.74 | 205.74 | 1.2355 [1.2351, 1.2360] | 1.2347 [1.2340, 1.2353] | E 1.2346 [1.2340, 1.2353] | 1.2355 [1.2350, 1.2358] | 0.0055 | -0.08 | above 1% (over E) (inc.) |
| EP | 166.81 | 282.69 | 1.6974 [1.6966, 1.6982] | 1.6962 [1.6952, 1.6972] | E 1.6961 [1.6952, 1.6971] | 1.6981 [1.6972, 1.6989] | 0.0090 | -0.07 | above 1% (over E) (inc.) |
| H5 | 166.82 | 167.91 | 1.0058 [1.0055, 1.0061] | 1.0051 [1.0046, 1.0056] | - | 1.0060 [1.0055, 1.0063] | 0.0038 | 0.00 | free within 1% (inc.) |
| RA | 167.04 | 167.04 | 0.9999 [0.9995, 1.0002] | 0.9991 [0.9986, 0.9996] | - | 1.0000 [0.9996, 1.0002] | 0.0037 | 0.03 | free within 1% (inc.) |
| ALL | 166.90 | 181.94 | 1.0905 [1.0901, 1.0909] | 1.0897 [1.0892, 1.0903] | - | 1.0908 [1.0904, 1.0911] | 0.0044 | -0.15 | above 1% (inc.) |
| R | 166.87 | 167.03 | 1.0007 [1.0004, 1.0011] | - | - | 1.0006 [1.0003, 1.0010] | 0.0042 | 0.06 | control (inc.) |
| CAL | 166.81 | 168.40 | 1.0091 [1.0087, 1.0094] | 1.0083 [1.0078, 1.0088] | - | 1.0091 [1.0086, 1.0094] | 0.0037 | 0.03 | control (inc.) |
