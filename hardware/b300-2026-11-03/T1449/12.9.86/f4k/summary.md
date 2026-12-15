# 12.9.86 f4k: 512 rounds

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
- `shape=f4k kernel=1 tiles=256 ctas=512 threads=512 dynamic=232448 launches_per_sample=16 rounds=512`
- `calibration b_us=93.17 cycles_per_ns=1.82859 tspin_cycles=1704`
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0001 [0.9995, 1.0006], sd per round 0.0059
- calibration (CAL, +1% tail spin): 1.0089 [1.0085, 1.0093]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 92.80 | 92.94 | 1.0019 [1.0015, 1.0022] | 1.0018 [1.0012, 1.0025] | - | 1.0021 [1.0015, 1.0025] | 0.0045 | -0.00 | free within 1% (inc.) |
| G1 | 92.80 | 102.77 | 1.1051 [1.1044, 1.1057] | 1.1051 [1.1042, 1.1059] | E 1.1030 [1.1023, 1.1038] | 1.1054 [1.1050, 1.1061] | 0.0074 | -0.02 | above 1% (over E) (inc.) |
| G2 | 92.89 | 114.40 | 1.2290 [1.2283, 1.2298] | 1.2290 [1.2280, 1.2301] | E 1.2268 [1.2259, 1.2277] | 1.2290 [1.2281, 1.2299] | 0.0090 | 0.05 | above 1% (over E) (inc.) |
| G3 | 92.81 | 113.53 | 1.2233 [1.2227, 1.2239] | 1.2233 [1.2224, 1.2241] | E 1.2210 [1.2203, 1.2218] | 1.2232 [1.2227, 1.2236] | 0.0071 | 0.04 | above 1% (over E) (inc.) |
| EP | 92.79 | 317.90 | 3.1745 [3.1307, 3.2184] | 3.1747 [3.1307, 3.2186] | E 3.1686 [3.1249, 3.2124] | 3.4181 [3.4140, 3.4212] | 0.5050 | -0.01 | above 1% (over E) (inc.) |
| H5 | 92.77 | 93.79 | 1.0108 [1.0104, 1.0112] | 1.0108 [1.0101, 1.0114] | - | 1.0109 [1.0104, 1.0110] | 0.0048 | -0.01 | above 1% (inc.) |
| RA | 92.78 | 92.65 | 0.9985 [0.9981, 0.9990] | 0.9985 [0.9979, 0.9992] | - | 0.9985 [0.9981, 0.9988] | 0.0049 | -0.02 | free within 1% (inc.) |
| ALL | 92.78 | 104.10 | 1.1201 [1.1196, 1.1207] | 1.1201 [1.1193, 1.1209] | - | 1.1203 [1.1200, 1.1210] | 0.0064 | 0.05 | above 1% (inc.) |
| EW | 92.70 | 92.66 | 0.9993 [0.9989, 0.9998] | 0.9993 [0.9986, 1.0001] | E 0.9975 [0.9969, 0.9981] | 0.9989 [0.9987, 0.9995] | 0.0057 | -0.02 | free within 1% (over E) (inc.) |
| G4 | 92.71 | 96.22 | 1.0352 [1.0346, 1.0358] | 1.0352 [1.0343, 1.0360] | E 1.0333 [1.0325, 1.0340] | 1.0360 [1.0352, 1.0369] | 0.0075 | 0.03 | above 1% (over E) (inc.) |
| G5 | 92.77 | 100.60 | 1.0823 [1.0816, 1.0830] | 1.0823 [1.0814, 1.0831] | - | 1.0831 [1.0826, 1.0838] | 0.0079 | 0.03 | above 1% (inc.) |
| G6 | 92.76 | 92.94 | 1.0028 [1.0024, 1.0032] | 1.0028 [1.0021, 1.0034] | E 1.0010 [1.0004, 1.0015] | 1.0027 [1.0023, 1.0029] | 0.0043 | -0.04 | free within 1% (over E) (inc.) |
| R | 92.76 | 92.74 | 1.0001 [0.9995, 1.0006] | - | - | 0.9999 [0.9995, 1.0002] | 0.0059 | 0.03 | control (inc.) |
| CAL | 92.78 | 93.57 | 1.0089 [1.0085, 1.0093] | 1.0088 [1.0082, 1.0095] | - | 1.0087 [1.0084, 1.0094] | 0.0047 | -0.07 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.0359 [1.0351, 1.0367] | 1.0365 [1.0360, 1.0373] | 0.0092 |
| G4 | G1 | 0.9368 [0.9360, 0.9376] | 0.9369 [0.9362, 0.9377] | 0.0091 |
| G5 | G1 | 0.9794 [0.9786, 0.9802] | 0.9796 [0.9789, 0.9803] | 0.0091 |
| G6 | G4 | 0.9688 [0.9680, 0.9695] | 0.9676 [0.9670, 0.9682] | 0.0083 |
