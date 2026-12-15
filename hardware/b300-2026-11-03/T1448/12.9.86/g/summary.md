# 12.9.86 g: 512 rounds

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
- `calibration b_us=646.392 cycles_per_ns=1.57328 tspin_cycles=10170`
- E-mapa: rank 0's FULL[0] as each rank's producer formed it, B (mapa.u64): `full0_rank0=0x408, full0_rank1=0x408,`, H9 (mapa.shared::cluster.u32): `full0_rank0=0x408, full0_rank1=0x408,`: the same
- checks: all ok; clock-event reasons seen: ['0x0', '0x1', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9999 [0.9987, 1.0012], sd per round 0.0148
- calibration (CAL, +1% tail spin): 1.0102 [1.0091, 1.0114]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 776.35 | 776.06 | 0.9993 [0.9983, 1.0002] | 0.9996 [0.9979, 1.0012] | - | 0.9996 [0.9992, 1.0001] | 0.0108 | -0.02 | free within 1% (inc.) |
| G1 | 778.44 | 1040.94 | 1.3386 [1.3371, 1.3401] | 1.3389 [1.3367, 1.3412] | E 1.3397 [1.3378, 1.3416] | 1.3356 [1.3344, 1.3374] | 0.0173 | 0.01 | above 1% (over E) (inc.) |
| G2 | 781.40 | 1229.33 | 1.5726 [1.5707, 1.5746] | 1.5731 [1.5703, 1.5759] | E 1.5740 [1.5715, 1.5765] | 1.5705 [1.5692, 1.5721] | 0.0220 | 0.02 | above 1% (over E) (inc.) |
| G3 | 780.97 | 1297.74 | 1.6590 [1.6569, 1.6612] | 1.6595 [1.6565, 1.6625] | E 1.6604 [1.6578, 1.6630] | 1.6570 [1.6533, 1.6591] | 0.0246 | 0.04 | above 1% (over E) (inc.) |
| EP | 780.50 | 1292.89 | 1.6490 [1.6465, 1.6514] | 1.6494 [1.6461, 1.6527] | E 1.6503 [1.6474, 1.6533] | 1.6507 [1.6492, 1.6521] | 0.0285 | -0.08 | above 1% (over E) (inc.) |
| H5 | 777.52 | 777.90 | 0.9996 [0.9984, 1.0007] | 0.9999 [0.9981, 1.0016] | - | 1.0000 [0.9997, 1.0005] | 0.0133 | -0.03 | free within 1% (inc.) |
| RA | 773.12 | 773.00 | 0.9990 [0.9980, 0.9999] | 0.9992 [0.9977, 1.0007] | - | 0.9993 [0.9988, 0.9997] | 0.0108 | -0.07 | free within 1% (inc.) |
| H9 | 761.79 | 762.67 | 1.0006 [0.9996, 1.0015] | 1.0008 [0.9992, 1.0024] | RA 1.0017 [1.0004, 1.0030] | 1.0001 [0.9996, 1.0008] | 0.0112 | -0.06 | free within 1% (over RA) (inc.) |
| ALL | 761.04 | 1029.22 | 1.3531 [1.3514, 1.3548] | 1.3534 [1.3511, 1.3557] | - | 1.3552 [1.3531, 1.3567] | 0.0197 | -0.05 | above 1% (inc.) |
| R | 762.55 | 762.36 | 0.9999 [0.9987, 1.0012] | - | - | 1.0000 [0.9995, 1.0008] | 0.0148 | 0.05 | control (inc.) |
| CAL | 769.37 | 776.34 | 1.0102 [1.0091, 1.0114] | 1.0105 [1.0087, 1.0123] | - | 1.0099 [1.0092, 1.0105] | 0.0135 | -0.06 | control (inc.) |
