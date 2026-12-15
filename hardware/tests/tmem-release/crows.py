#!/usr/bin/env python3
"""Row lists for consumer.cu (T1522). Usage: crows.py PROFILE [LAUNCH_SCALE]
Each line: op sh sy cp geom flood d0 e0 dr launches trials (consumer.cu's main reads them).
Profiles:
  csmoke  one launch of a few rows of each kind;
  csweep  every kernel: Q and F of every op, flag and shape, the E calibration of every op and flag, R (dr 0, 64, 256,
          1024) of every op and flag with the loop L and of every shape with cta and relaxed; then each lever (two CTAs
          per SM, Tensor Memory flood, shared-memory flood, no producer spin) on every op's Q rows and their R and E
          calibrations with cta and relaxed;
  cstress the rows whose operation the audit finds issued before the flag load's value returns in some build
          (relaxed, shape N) and the acquire rows of shape N and O, beside their R calibrations, under every lever,
          with many launches; the single loads of the gpu and cluster flags after a longer spin (e0 8192, 1024),
          as their releases take longer."""
import sys

prof = sys.argv[1]
scale = int(sys.argv[2]) if len(sys.argv) > 2 else 1
rows = []
OPS = ['ld', 'st', 'mma']
SYS = ['cta', 'cluster', 'gpu', 'rfence', 'relaxed']
SHS = ['L', 'U', 'O', 'N', 'P', 'PN']


def row(op, sh, sy, cp, geom=1, flood=0, d0=256, e0=512, dr=0, launches=8, trials=2048):
    rows.append(f"{op} {sh} {sy} {cp} {geom} {flood} {d0} {e0} {dr} {launches * scale} {trials}")


def has_r(sh, sy):
    return sh == 'L' or sy in ('cta', 'relaxed')


LEVERS = [dict(geom=2), dict(flood=1), dict(flood=2), dict(d0=0), dict(geom=2, flood=2)]
if prof == 'csmoke':
    for op in OPS:
        for sh in SHS:
            row(op, sh, 'cta', 'Q', launches=1)
        row(op, 'N', 'relaxed', 'Q', launches=1)
        row(op, 'L', 'gpu', 'F', launches=1)
        row(op, 'L', 'cta', 'E', launches=1)
        row(op, 'L', 'cta', 'R', dr=256, launches=1)
        row(op, 'N', 'relaxed', 'R', dr=64, launches=1, flood=2)
        row(op, 'L', 'cluster', 'Q', launches=1, geom=2, flood=1)
elif prof == 'csweep':
    for op in OPS:
        for sy in SYS:
            for sh in SHS:
                for cp in ('Q', 'F'):
                    row(op, sh, sy, cp)
                if has_r(sh, sy):
                    for dr in (0, 64, 256, 1024):
                        row(op, sh, sy, 'R', dr=dr)
            row(op, 'L', sy, 'E')
            row(op, 'L', sy, 'E', d0=1024)
        for lv in LEVERS:
            for sy in ('cta', 'relaxed'):
                for sh in SHS:
                    row(op, sh, sy, 'Q', **lv)
                    row(op, sh, sy, 'R', dr=64, **lv)
                row(op, 'L', sy, 'E', **lv)
elif prof == 'cstress':
    for op in OPS:
        for lv in [dict()] + LEVERS:
            for sy, sh in [('relaxed', 'N'), ('cta', 'N'), ('cta', 'O'), ('gpu', 'N'), ('rfence', 'N'), ('cluster', 'N'),
                           ('cta', 'PN'), ('cluster', 'PN'), ('relaxed', 'PN')]:
                # the consumer's single load comes after a spin in [0, e0): long enough to meet the slower releases
                row(op, sh, sy, 'Q', launches=32, e0={'gpu': 8192, 'cluster': 1024}.get(sy, 512), **lv)
            row(op, 'N', 'relaxed', 'F', launches=8, **lv)
            for dr in (0, 64):
                row(op, 'N', 'relaxed', 'R', dr=dr, launches=8, **lv)
                row(op, 'N', 'cta', 'R', dr=dr, launches=8, **lv)
else:
    sys.exit('unknown profile ' + prof)
print('\n'.join(rows))
