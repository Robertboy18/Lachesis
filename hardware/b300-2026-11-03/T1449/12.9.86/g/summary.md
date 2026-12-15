# 12.9.86 g: 512 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13040`
- `arm=B threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=E threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G1 threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G2 threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G3 threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=EP threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=H5 threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=RA threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=H9 threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=ALL threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=EW threads=416 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G4 threads=416 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G5 threads=416 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=G6 threads=416 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=R threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `arm=CAL threads=384 regs=54 local_bytes=0 footprint=231424 per_sm=233472`
- `shape=g kernel=2 tiles=512 ctas=1024 threads=384 dynamic=230400 launches_per_sample=4 rounds=512`
- `calibration b_us=1295.26 cycles_per_ns=1.65548 tspin_cycles=21443`
- E-mapa: rank 0's FULL[0] as each rank's producer formed it, B (mapa.u64): `full0_rank0=0x408, full0_rank1=0x408,`, H9 (mapa.shared::cluster.u32): `full0_rank0=0x408, full0_rank1=0x408,`: the same
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0097 [1.0026, 1.0167], sd per round 0.0813
- calibration (CAL, +1% tail spin): 1.0332 [1.0243, 1.0422]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 785.07 | 786.26 | 1.0051 [0.9983, 1.0118] | 1.0024 [0.9922, 1.0126] | - | 1.0006 [1.0002, 1.0012] | 0.0777 | 0.10 | straddles 1% (inc.) |
| G1 | 791.32 | 1052.87 | 1.3802 [1.3643, 1.3962] | 1.3780 [1.3584, 1.3976] | E 1.3787 [1.3616, 1.3959] | 1.3408 [1.3390, 1.3428] | 0.1836 | 0.61 | above 1% (over E) (inc.) |
| G2 | 793.88 | 1243.55 | 1.6559 [1.6398, 1.6721] | 1.6509 [1.6304, 1.6714] | E 1.6550 [1.6363, 1.6736] | 1.5843 [1.5795, 1.5885] | 0.1858 | 0.32 | above 1% (over E) (inc.) |
| G3 | 796.78 | 1303.98 | 1.7248 [1.7112, 1.7384] | 1.7170 [1.6998, 1.7342] | E 1.7258 [1.7076, 1.7439] | 1.6608 [1.6573, 1.6647] | 0.1563 | 0.48 | above 1% (over E) (inc.) |
| EP | 795.67 | 1313.30 | 1.6149 [1.5992, 1.6306] | 1.6114 [1.5917, 1.6312] | E 1.6152 [1.5969, 1.6335] | 1.6533 [1.6509, 1.6556] | 0.1807 | 0.54 | above 1% (over E) (inc.) |
| H5 | 789.59 | 789.48 | 1.0072 [0.9998, 1.0146] | 1.0025 [0.9934, 1.0117] | - | 1.0001 [0.9996, 1.0007] | 0.0849 | 0.18 | straddles 1% (inc.) |
| RA | 785.73 | 786.17 | 1.0001 [0.9927, 1.0074] | 0.9971 [0.9866, 1.0077] | - | 0.9993 [0.9988, 0.9998] | 0.0852 | 0.30 | free within 1% (inc.) |
| H9 | 779.16 | 779.44 | 0.9909 [0.9836, 0.9982] | 0.9883 [0.9781, 0.9984] | RA 0.9964 [0.9870, 1.0058] | 0.9996 [0.9991, 1.0002] | 0.0840 | -0.02 | free within 1% (over RA) (inc.) |
| ALL | 775.47 | 1040.37 | 1.3743 [1.3589, 1.3898] | 1.3692 [1.3518, 1.3865] | - | 1.3591 [1.3557, 1.3630] | 0.1779 | 0.61 | above 1% (inc.) |
| EW | 776.31 | 775.54 | 1.0021 [0.9953, 1.0089] | 0.9983 [0.9890, 1.0076] | E 1.0040 [0.9930, 1.0149] | 0.9987 [0.9982, 0.9992] | 0.0780 | -0.05 | straddles 1% (over E) (inc.) |
| G4 | 779.99 | 997.96 | 1.2609 [1.2507, 1.2710] | 1.2544 [1.2430, 1.2659] | E 1.2630 [1.2489, 1.2770] | 1.2785 [1.2757, 1.2812] | 0.1167 | 0.28 | above 1% (over E) (inc.) |
| G5 | 783.62 | 1205.14 | 1.6282 [1.6148, 1.6417] | 1.6198 [1.6038, 1.6358] | - | 1.5602 [1.5557, 1.5652] | 0.1551 | 0.50 | above 1% (inc.) |
| G6 | 782.79 | 783.64 | 1.0122 [1.0034, 1.0209] | 1.0067 [0.9970, 1.0163] | E 1.0128 [1.0009, 1.0247] | 1.0013 [1.0008, 1.0019] | 0.1005 | 0.07 | straddles 1% (over E) (inc.) |
| R | 784.96 | 786.08 | 1.0097 [1.0026, 1.0167] | - | - | 1.0004 [0.9999, 1.0009] | 0.0813 | 0.18 | control (inc.) |
| CAL | 781.94 | 798.74 | 1.0332 [1.0243, 1.0422] | 1.0284 [1.0178, 1.0390] | - | 1.0189 [1.0179, 1.0199] | 0.1028 | -0.07 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.2629 [1.2520, 1.2739] | 1.2818 [1.2767, 1.2860] | 0.1267 |
| G4 | G1 | 0.9302 [0.9165, 0.9440] | 0.9569 [0.9539, 0.9593] | 0.1583 |
| G5 | G1 | 1.1962 [1.1802, 1.2123] | 1.1543 [1.1510, 1.1583] | 0.1850 |
| G6 | G4 | 0.8101 [0.7995, 0.8207] | 0.7841 [0.7823, 0.7856] | 0.1220 |
