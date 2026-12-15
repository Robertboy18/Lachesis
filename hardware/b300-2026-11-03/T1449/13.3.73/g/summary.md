# 13.3.73 g: 512 rounds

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
- `calibration b_us=750.576 cycles_per_ns=1.6234 tspin_cycles=12185`
- E-mapa: rank 0's FULL[0] as each rank's producer formed it, B (mapa.u64): `full0_rank0=0x408, full0_rank1=0x408,`, H9 (mapa.shared::cluster.u32): `full0_rank0=0x408, full0_rank1=0x408,`: the same
- checks: all ok; clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0371 [1.0129, 1.0613], sd per round 0.2787
- calibration (CAL, +1% tail spin): 1.0805 [1.0541, 1.1070]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| E | 1300.04 | 1299.99 | 1.0537 [1.0279, 1.0796] | 1.1120 [1.0674, 1.1565] | - | 0.9997 [0.9989, 1.0007] | 0.2976 | -0.02 | above 1% (inc.) |
| G1 | 1302.44 | 1583.13 | 1.2955 [1.2663, 1.3246] | 1.3414 [1.2957, 1.3872] | E 1.3055 [1.2682, 1.3428] | 1.2216 [1.2199, 1.2231] | 0.3356 | -0.04 | above 1% (over E) (inc.) |
| G2 | 1300.35 | 2172.78 | 1.8211 [1.7771, 1.8651] | 1.8968 [1.8287, 1.9648] | E 1.8852 [1.8142, 1.9561] | 1.7204 [1.6318, 1.7953] | 0.5069 | -0.07 | above 1% (over E) (inc.) |
| G3 | 1298.70 | 2340.46 | 1.9515 [1.9029, 2.0001] | 2.0030 [1.9358, 2.0702] | E 2.0125 [1.9359, 2.0891] | 1.8439 [1.7592, 1.8831] | 0.5598 | 0.02 | above 1% (over E) (inc.) |
| EP | 1296.14 | 1605.68 | 1.4334 [1.3981, 1.4688] | 1.4877 [1.4358, 1.5397] | E 1.4457 [1.4001, 1.4914] | 1.2535 [1.2486, 1.2624] | 0.4071 | 0.01 | above 1% (over E) (inc.) |
| H5 | 1294.69 | 1295.63 | 1.0697 [1.0419, 1.0975] | 1.1163 [1.0735, 1.1590] | - | 1.0006 [1.0000, 1.0017] | 0.3199 | -0.02 | above 1% (inc.) |
| RA | 1294.98 | 1295.82 | 1.0526 [1.0257, 1.0796] | 1.0861 [1.0474, 1.1247] | - | 1.0000 [0.9993, 1.0006] | 0.3101 | 0.02 | above 1% (inc.) |
| H9 | 1297.38 | 1296.77 | 1.0319 [1.0070, 1.0569] | 1.0641 [1.0282, 1.1000] | RA 1.0527 [1.0186, 1.0869] | 0.9996 [0.9989, 1.0003] | 0.2877 | -0.11 | above 1% (over RA) (inc.) |
| ALL | 1298.28 | 1581.44 | 1.3364 [1.3036, 1.3692] | 1.3664 [1.3225, 1.4104] | - | 1.2245 [1.2215, 1.2298] | 0.3778 | 0.06 | above 1% (inc.) |
| EW | 1299.21 | 1299.48 | 1.0494 [1.0219, 1.0770] | 1.0810 [1.0421, 1.1198] | E 1.0783 [1.0360, 1.1206] | 0.9993 [0.9987, 0.9998] | 0.3172 | -0.01 | above 1% (over E) (inc.) |
| G4 | 1301.06 | 1523.29 | 1.2519 [1.2236, 1.2802] | 1.2868 [1.2470, 1.3266] | E 1.2807 [1.2380, 1.3233] | 1.1777 [1.1754, 1.1802] | 0.3260 | -0.06 | above 1% (over E) (inc.) |
| G5 | 1301.58 | 2094.86 | 1.8057 [1.7617, 1.8497] | 1.8989 [1.8248, 1.9730] | - | 1.6849 [1.5937, 1.7837] | 0.5066 | -0.01 | above 1% (inc.) |
| G6 | 1299.92 | 1300.88 | 1.0249 [1.0000, 1.0499] | 1.0475 [1.0145, 1.0805] | E 1.0508 [1.0131, 1.0886] | 1.0016 [1.0008, 1.0023] | 0.2873 | 0.12 | above 1% (over E) (inc.) |
| R | 1297.70 | 1297.02 | 1.0371 [1.0129, 1.0613] | - | - | 0.9998 [0.9993, 1.0004] | 0.2787 | 0.01 | control (inc.) |
| CAL | 1297.04 | 1306.75 | 1.0805 [1.0541, 1.1070] | 1.1024 [1.0690, 1.1357] | - | 1.0073 [1.0057, 1.0086] | 0.3049 | -0.04 | control (inc.) |

| route | over | mean [95%] | median [95%] | sd |
|---|---|---|---|---|
| G4 | EW | 1.2767 [1.2396, 1.3138] | 1.2092 [1.1816, 1.2773] | 0.4273 |
| G4 | G1 | 1.0265 [0.9934, 1.0596] | 0.9634 [0.9605, 0.9663] | 0.3810 |
| G5 | G1 | 1.4735 [1.4274, 1.5195] | 1.3972 [1.2651, 1.4654] | 0.5301 |
| G6 | G4 | 0.8843 [0.8518, 0.9167] | 0.8200 [0.7820, 0.8495] | 0.3735 |
