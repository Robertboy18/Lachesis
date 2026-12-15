#!/usr/bin/env python3
"""audit.py SASS...: per kernel of test.cu and probe.ptx, the barrier instructions ptxas emitted.

Prints one line per kernel and file: the row, its barrier instructions in program order, how many name barrier 1 against
the PTX lines on barrier 1 (`ok` when equal, `MERGED` when fewer, `MORE` when ptxas duplicated one), and whether every
barrier-1 SASS instruction whose PTX line omits the count carries none and every other carries its count (`omit=bare`:
as many bare barrier-1 instructions as PTX lines omitting the count), or not (`omit=COUNT`). A non-aligned `barrier.sync` also gets an out-of-line copy for a diverged warp,
`WARPSYNC.COLLECTIVE` ... `BAR.SYNC Rx, Rx` ... `ENDCOLLECTIVE`, its barrier id and count packed in Rx (id in bits 0-3,
count from bit 16); the audit resolves them from the immediates moved into the registers (`MOV`, `IMAD.MOV`, or an
`HFMA2 Rx, -RZ, RZ, hi, lo` loading two fp16 halves) and prints the copy as
`fallback(id, count)` (count 0x0: the omitted count), counted apart (`fb1` on barrier 1, `fb1_zero` of them with count 0).
The last line counts kernels not `ok`."""
import re, struct, sys
Q = ['mix', 'mixbar', 'mix3', 'mix3o', 'both', 'both3', 'lone', 'cnt']
M = ['so', 'ao', 'aobar', 'nobar', 'late']
# barrier-1 PTX lines per kq kernel (warp 0's line, warp 1's, the rescue) and how many omit the count
Q1 = {'mix': (2, 1, 1), 'mixbar': (2, 1, 1), 'mix3': (2, 1, 1), 'mix3o': (2, 1, 1), 'both': (2, 1, 1),
      'both3': (2, 1, 1), 'lone': (1, 1, 1), 'cnt': (1, 1, 1)}
OMIT1 = {'mix': 2, 'mixbar': 2, 'mix3': 2, 'mix3o': 3, 'both': 0, 'both3': 0, 'lone': 2, 'cnt': 3}
M1 = {'so': 2, 'ao': 2, 'aobar': 2, 'nobar': 0, 'late': 2}
O = ['ord_eo_w2', 'ord_oe_w2', 'ord_oa_w2', 'ord_ao_w2', 'seq_w2', 'seq4_w4']   # each: two barrier-1 lines, one omitting the count
bad = 0
for fn in sys.argv[1:]:
    cur, bars = None, {}
    for line in open(fn, errors='replace'):
        m = re.search(r'Function : (\S+)', line)
        if m:
            cur = m.group(1); bars[cur] = []; regs, cnt, bid = {}, {}, {}; continue
        m = re.search(r'/\*[0-9a-f]{4,}\*/\s+(.*?)\s*;', line)
        if not cur or not m:
            continue
        ins = re.sub(r'\s+', ' ', m.group(1)).strip()
        mv = re.match(r'(?:IMAD\.MOV\.U32 (R\d+), RZ, RZ,|MOV (R\d+),) (\S+)$', ins)
        if mv:
            regs[mv.group(1) or mv.group(2)] = mv.group(3)
        mh = re.match(r'HFMA2 (R\d+), -RZ, RZ, (\S+), (\S+)$', ins)   # a constant loaded as two fp16 halves
        if mh:
            h = lambda x: struct.unpack('<H', struct.pack('<e', float(x)))[0]
            regs[mh.group(1)] = hex((h(mh.group(2)) << 16) | h(mh.group(3)))
        ms = re.match(r'SHF\.L\.U32 (R\d+), \1, 0x10, RZ$', ins)
        if ms:
            cnt[ms.group(1)] = regs.get(ms.group(1), '?')
        ml = re.match(r'LOP3\.LUT (R\d+), \1, 0xf, (R\d+), 0xf8, !PT$', ins)
        if ml:
            bid[ml.group(1)] = regs.get(ml.group(2), '?')
        if re.search(r'\bBAR\.(SYNC|ARV|RED)', ins):
            mf = re.search(r'BAR\.(\S+) (R\d+), \2$', ins)
            if mf:
                ins = f"{'@' + ins.split()[0][1:] + ' ' if ins.startswith('@') else ''}fallback(BAR.{mf.group(1)} {bid.get(mf.group(2), '?')}, {cnt.get(mf.group(2), '?')})"
            bars[cur].append(ins)
    for f, bs in sorted(bars.items()):
        b1 = [b for b in bs if re.search(r'BAR\.\S+ 0x1\b', b) and 'fallback' not in b]
        fb1 = [b for b in bs if re.search(r'fallback\(BAR\.\S+ 0x1,', b)]
        fb1z = [b for b in fb1 if b.endswith(', 0x0)')]
        mq = re.match(r'_Z2kqILi(\d+)ELi(\d+)ELi(\d+)EEv1P', f)
        mm = re.match(r'_Z2kmILi(\d+)ELi(\d+)EEv1P', f)
        mo = re.match(r'_Z2koILi(\d+)ELi(\d+)EEv1P', f)
        if mq:
            v, w, lit = map(int, mq.groups())
            s = Q[v]
            a, b, r = Q1[s]
            want = a + (b if w == 3 else 0) + (0 if lit else r)
            pre = ('hang' if s == 'lone' else 'lit') if lit else ('q' if s.startswith('mix') else 'cnt' if s == 'cnt' else 'cal')
            name = f"{pre}_w{w}" if s == "cnt" else f"{pre}_{s}_w{w}"
            omit_want = OMIT1[s] - (1 if lit and s not in ('both', 'both3') else 0)
        elif mm:
            v, sp = map(int, mm.groups())
            s = M[v]
            want = M1[s]
            name = f"{'cal' if s in ('nobar', 'late') else 'm'}_{s}_w2_{'s' if sp else 'g'}"
            omit_want = 0 if s == 'nobar' else 1
        elif mo:
            name = O[int(mo.group(1))]; want = 2; omit_want = 1
        elif f.startswith(('omit_', 'given_')):
            want = 1; name = f; omit_want = 1 if f.startswith('omit_') else 0
        else:
            continue
        bare = [b for b in b1 if re.search(r'BAR\.SYNC\S* 0x1$', b)]
        verdict = 'ok' if len(b1) == want else ('MERGED' if len(b1) < want else 'MORE')
        omit = 'bare' if len(bare) == omit_want else 'COUNT'
        if verdict != 'ok' or omit != 'bare':
            bad += 1
        print(f"{fn.rsplit('/', 1)[-1]} {name} bar1_lines={want} bar1_sass={len(b1)} {verdict} omitted={omit_want} bare={len(bare)} omit={omit} fb1={len(fb1)} fb1_zero={len(fb1z)} :: {' | '.join(bs)}")
print(f"kernels not ok: {bad}")
