# 13.3.73 g: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=E regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G1 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G2 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G3 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=EP regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=H5 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=RA regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=H9 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=ALL regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=R regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=CAL regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `shape=g kernel=2 tiles=512 ctas=1024 threads=384 dynamic=230400 launches_per_sample=4 rounds=512`
- `calibration b_us=643.296 cycles_per_ns=1.55165 tspin_cycles=9982`
- E-mapa: rank 0's FULL[0] as each rank's producer formed it, B (mapa.u64): `full0_rank0=0x408, full0_rank1=0x408,`, H9 (mapa.shared::cluster.u32): `full0_rank0=0x408, full0_rank1=0x408,`: the same
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9993 [0.9983, 1.0003], sd per round 0.0116
- calibration (CAL, +1% tail spin): 1.0117 [1.0105, 1.0130]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 775.09 | 773.66 | 0.9987 [0.9974, 0.9999] | 0.9995 [0.9979, 1.0012] | - | 0.9999 [0.9994, 1.0003] | 0.0144 | -0.07 | free within 1% (inc.) |
| G1 | 777.28 | 1042.11 | 1.3430 [1.3413, 1.3447] | 1.3441 [1.3420, 1.3462] | E 1.3450 [1.3427, 1.3473] | 1.3389 [1.3375, 1.3408] | 0.0196 | 0.04 | above 1% (over E) (inc.) |
| G2 | 779.89 | 1226.79 | 1.5743 [1.5725, 1.5761] | 1.5755 [1.5732, 1.5779] | E 1.5767 [1.5739, 1.5794] | 1.5721 [1.5705, 1.5734] | 0.0207 | -0.08 | above 1% (over E) (inc.) |
| G3 | 780.24 | 1296.72 | 1.6624 [1.6602, 1.6646] | 1.6638 [1.6610, 1.6666] | E 1.6649 [1.6619, 1.6680] | 1.6594 [1.6575, 1.6622] | 0.0252 | -0.04 | above 1% (over E) (inc.) |
| EP | 778.89 | 1284.23 | 1.6422 [1.6399, 1.6446] | 1.6436 [1.6407, 1.6465] | E 1.6447 [1.6416, 1.6479] | 1.6433 [1.6414, 1.6450] | 0.0275 | 0.02 | above 1% (over E) (inc.) |
| H5 | 775.92 | 777.84 | 1.0024 [1.0015, 1.0034] | 1.0032 [1.0018, 1.0047] | - | 1.0018 [1.0012, 1.0022] | 0.0110 | 0.04 | free within 1% (inc.) |
| RA | 770.60 | 769.06 | 0.9998 [0.9989, 1.0008] | 1.0007 [0.9993, 1.0020] | - | 0.9996 [0.9991, 1.0001] | 0.0111 | 0.01 | free within 1% (inc.) |
| H9 | 761.60 | 761.40 | 1.0005 [0.9995, 1.0015] | 1.0013 [0.9999, 1.0027] | RA 1.0008 [0.9994, 1.0021] | 0.9998 [0.9993, 1.0003] | 0.0111 | -0.04 | free within 1% (over RA) (inc.) |
| ALL | 759.33 | 1029.30 | 1.3542 [1.3524, 1.3560] | 1.3553 [1.3531, 1.3575] | - | 1.3569 [1.3545, 1.3594] | 0.0206 | -0.03 | above 1% (inc.) |
| R | 760.57 | 760.60 | 0.9993 [0.9983, 1.0003] | - | - | 0.9996 [0.9993, 1.0004] | 0.0116 | -0.04 | control (inc.) |
| CAL | 763.29 | 774.14 | 1.0117 [1.0105, 1.0130] | 1.0126 [1.0110, 1.0141] | - | 1.0097 [1.0091, 1.0101] | 0.0144 | -0.11 | control (inc.) |
