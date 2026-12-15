# 12.9.86 witness: 400 rounds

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
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=400`
- `calibration b_us=12.7982 cycles_per_ns=1.95654 spin_cycles=250 launches_per_sample=237`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x1']
- noise floor (A/A, R over B): 1.0001 [1.0000, 1.0002], sd per round 0.0007
- calibration (CAL, +1% start spin): 1.0417 [1.0415, 1.0418]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 12.79 | 12.79 | 1.0001 [1.0000, 1.0002] | - | - | 1.0000 [1.0000, 1.0001] | 0.0007 | 0.04 | control |
| E | 12.79 | 12.99 | 1.0154 [1.0153, 1.0155] | 1.0153 [1.0152, 1.0154] | - | 1.0155 [1.0154, 1.0155] | 0.0008 | -0.04 | above 1% (over R) |
| A | 12.79 | 12.99 | 1.0157 [1.0156, 1.0158] | 1.0156 [1.0155, 1.0157] | 1.0003 [1.0002, 1.0004] (E) | 1.0157 [1.0157, 1.0158] | 0.0008 | 0.19 | free within 1% (over E) |
| G1 | 12.79 | 13.10 | 1.0242 [1.0241, 1.0243] | 1.0241 [1.0240, 1.0242] | 1.0087 [1.0086, 1.0088] (E) | 1.0242 [1.0241, 1.0243] | 0.0008 | 0.10 | free within 1% (over E) |
| G7 | 12.79 | 13.02 | 1.0182 [1.0181, 1.0183] | 1.0181 [1.0180, 1.0182] | 1.0028 [1.0026, 1.0029] (E) | 1.0182 [1.0182, 1.0183] | 0.0008 | 0.10 | free within 1% (over E) |
| F | 12.79 | 13.07 | 1.0222 [1.0221, 1.0223] | 1.0221 [1.0220, 1.0222] | 1.0064 [1.0063, 1.0065] (A) | 1.0222 [1.0222, 1.0223] | 0.0007 | 0.04 | free within 1% (over A) |
| G8 | 12.79 | 13.16 | 1.0286 [1.0286, 1.0287] | 1.0285 [1.0284, 1.0286] | 1.0130 [1.0129, 1.0131] (E) | 1.0287 [1.0286, 1.0287] | 0.0007 | 0.06 | above 1% (over E) |
| G9 | 12.79 | 13.24 | 1.0356 [1.0355, 1.0357] | 1.0355 [1.0354, 1.0356] | 1.0199 [1.0198, 1.0200] (E) | 1.0356 [1.0356, 1.0357] | 0.0008 | 0.02 | above 1% (over E) |
| CAL | 12.79 | 13.32 | 1.0417 [1.0415, 1.0418] | 1.0416 [1.0414, 1.0417] | - | 1.0415 [1.0414, 1.0416] | 0.0012 | -0.04 | control |

| compound | over | mean [95%] | median [95%] | sd | reading |
|---|---|---|---|---|---|
| G1 | A | 1.0084 [1.0083, 1.0085] | 1.0084 [1.0082, 1.0085] | 0.0010 | free within 1% |
| G1 | B | 1.0242 [1.0241, 1.0243] | 1.0242 [1.0241, 1.0243] | 0.0008 | above 1% |
| G7 | G1 | 0.9941 [0.9940, 0.9942] | 0.9942 [0.9941, 0.9943] | 0.0010 | free within 1% |
| G7 | F | 0.9961 [0.9960, 0.9962] | 0.9961 [0.9960, 0.9962] | 0.0010 | free within 1% |
| G8 | G7 | 1.0102 [1.0101, 1.0103] | 1.0102 [1.0102, 1.0103] | 0.0010 | above 1% |
| G9 | G8 | 1.0068 [1.0067, 1.0069] | 1.0067 [1.0066, 1.0068] | 0.0010 | free within 1% |
