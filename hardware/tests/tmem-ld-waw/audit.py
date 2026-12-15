#!/usr/bin/env python3
"""audit.py SASS...: for every kernel of test.cu (k<ROW,W,QL>), probe.cu (p<Q>) and litmus.ptx (lit), where the writes
the question asks about sit relative to the measured tcgen05.ld and whether they wait for it.

The measured load is the first LDTM.x<W> with a write scoreboard whose Tensor Memory address has no offset (queue loads
read +0x80 and +0xa0, and ptxas gives them no scoreboard). Control bits (bits 105-127 of each 128-bit instruction, as
T1508's audit): write scoreboard, read scoreboard, wait mask over SB0-SB5; a DEPBAR on the scoreboard counts as a wait.
From the measured load on, the audit reports the first instruction of each kind and whether it issues before any wait on
the load's scoreboard (`NO WAIT`), waits on it itself (`waits`), or comes after such a wait (`after the wait`):
  dest   the first write into the load's destination registers, whatever writes it (the PTX overwrite of R_PMOV and
         the probe's register rows may land in another register: ptxas's SEL reads the loaded one, a true dependency)
  addr   a write to the load's address register (R_ADDR: the predicated add)
  STTM   a tcgen05.st (R_ST: the store over the loaded cells)
  LDTM   another tcgen05.ld (a second load into the same registers, probe p5, counts as dest)
  STS    a shared store (R_XW, R_XWR: the flag that releases warp 4's overwrite; `absent`: it issues before the load)
  UTCHMMA, UTCCP  an MMA or a copy (probe p9, p10: over the loaded cells)
The last lines count kernels whose question instruction issues with no wait on the load (the rows hardware decides)
and kernels with any write into the load's destination registers before a wait on it (an output dependency left to
the machine). A kernel with no LDTM (litmus.ptx: a load whose value is dead is deleted) says `NO MEASURED LDTM`."""
import re, sys

def parse(path):
    funcs, cur, ins = {}, None, None
    for l in open(path):
        m = re.match(r'\s*Function : (\S+)', l)
        if m:
            cur = m.group(1); funcs[cur] = []; continue
        m = re.match(r'\s*/\*([0-9a-f]{4,6})\*/\s+(.*?);\s*/\* (0x[0-9a-f]+) \*/', l)
        if m:
            ins = (int(m.group(1), 16), re.sub(r'\s+', ' ', m.group(2).strip())); continue
        m = re.match(r'\s*/\* (0x[0-9a-f]+) \*/', l)
        if m and ins is not None and cur is not None:
            c = int(m.group(1), 16) >> 41
            wb, rb, wm = (c >> 5) & 7, (c >> 8) & 7, (c >> 11) & 63
            funcs[cur].append(dict(addr=ins[0], op=ins[1], wr=None if wb == 7 else wb, rd=None if rb == 7 else rb,
                                   wait=[i for i in range(6) if wm >> i & 1]))
            ins = None
    return funcs

def written(op):
    s = re.sub(r'^@!?U?P[T0-9]+ ', '', op)
    parts = s.split(' ', 1)
    if len(parts) < 2 or parts[0].startswith(('ST', 'BRA', 'NOP', 'BAR', 'FENCE', 'EXIT', 'RED', 'ATOMS', 'DEPBAR', 'UTC', 'WARPSYNC', 'BSYNC', 'BSSY', 'SYNCS')):
        return None
    m = re.match(r'(U?R\d+)', parts[1])
    return m.group(1) if m else None

ROWS = {0: 'st', 1: 'addr', 2: 'pmov', 3: 'xw', 4: 'xwr'}
WANT = {'st': 'STTM', 'addr': 'addr', 'pmov': 'dest', 'xw': 'STS', 'xwr': 'STS'}
PROBE = {0: 'dest', 1: 'dest', 2: 'dest', 3: 'addr', 4: 'STTM', 5: 'dest', 6: 'dest', 7: 'dest', 8: 'dest', 9: 'UTCHMMA', 10: 'UTCCP', 11: 'dest'}
nowait = destnowait = 0
for path in sys.argv[1:]:
    for f, code in sorted(parse(path).items()):
        mk = re.match(r'_Z1kILi(\d)ELi(\d+)ELi(\d)EEv1P', f)
        mp = re.match(r'_Z1pILi(\d+)EEv1P', f)
        if mk:
            row, W, QL = ROWS[int(mk.group(1))], int(mk.group(2)), int(mk.group(3)); name = f"{row}_x{W}_q{QL}"; want = WANT[row]
        elif mp:
            q = int(mp.group(1)); name = f"probe_p{q}"; want = PROBE[q]; W = None
        elif f == 'lit':   # litmus.ptx, the litmus program
            name = 'litmus'; want = 'dest'; W = None
        else:
            continue
        i0 = next((i for i, x in enumerate(code) if re.search(r'LDTM\.x(\d+) R\d+, tmem\[UR\d+\]', x['op']) and x['wr'] is not None
                   and (W is None or f'LDTM.x{W} ' in x['op'])), None)
        if i0 is None:
            print(f"{path.rsplit('/', 1)[-1]} {name} NO MEASURED LDTM"); continue
        m = re.search(r'LDTM\.x(\d+) R(\d+), tmem\[(UR\d+)\]', code[i0]['op'])
        n, base, ur, sb = int(m.group(1)), int(m.group(2)), m.group(3), code[i0]['wr']
        waited, seen, ev = None, {}, []
        for x in code[i0 + 1:]:
            this_waits = sb in x['wait'] or re.search(rf'DEPBAR\S* SB{sb}, 0x0\b', x['op'])
            w = written(x['op']); op = re.sub(r'^@!?U?P[T0-9]+ ', '', x['op'])
            kind = None
            if w and w.startswith('R') and base <= int(w[1:]) < base + n: kind = 'dest'
            elif w == ur: kind = 'addr'
            elif op.startswith('STTM'): kind = 'STTM'
            elif op.startswith('LDTM'): kind = 'LDTM'
            elif op.startswith('STS'): kind = 'STS'
            elif op.startswith('UTCHMMA') or op.startswith('UTCQMMA') or op.startswith('UTCMMA'): kind = 'UTCHMMA'
            elif op.startswith('UTCCP'): kind = 'UTCCP'
            if kind and kind not in seen:
                seen[kind] = 'after the wait' if waited else 'waits' if this_waits else 'NO WAIT'
                ev.append(f"{kind}: {x['addr']:04x} {x['op']} [{seen[kind]}]")
            if this_waits and waited is None:
                waited = f"{x['addr']:04x} {op.split()[0]}"
            if want in seen and waited:
                break
        q = seen.get(want, 'absent')
        nowait += q == 'NO WAIT'; destnowait += seen.get('dest') == 'NO WAIT'
        print(f"{path.rsplit('/', 1)[-1]} {name} load {code[i0]['addr']:04x} {code[i0]['op']} sb{sb} first-wait {waited} question[{want}]={q} :: " + ' | '.join(ev))
print(f"kernels whose question instruction issues before any wait on the load: {nowait}")
print(f"kernels with a write into the load's destination registers before any wait on it: {destnowait}")
