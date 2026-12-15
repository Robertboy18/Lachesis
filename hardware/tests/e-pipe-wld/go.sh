#!/bin/bash
# E-pipe-wld: compile-only price of `tcgen05.wait::ld.sync.aligned;` before each of fa4's 32 unwaited tcgen05.st sites.
# No GPU, and it never connects to another machine.
set -euo pipefail

cd "$(dirname "$0")"
H=$PWD
OUT=${OUT:-$H/out}
VERSIONS=${VERSIONS:-12.9 13.0 13.1 13.2 13.3 13.4}
ARCHS=${ARCHS:-sm_100a sm_103a}
KERNELS="fa4-1cta fa4-clc-causal"
B=$OUT/build

mkdir -p "$B" "$OUT/sass"
exec > >(tee -a "$OUT/go.log") 2>&1

die() {
  echo "E-pipe-wld: $*" >&2
  exit 1
}

# ptxas and cuobjdump of CUDA version v: $CUDA_ROOT_<v with _ for .> if set, else $CUDA_PREFIX<v> (default /usr/local/cuda-<v>).
cuda_root() {
  local var=CUDA_ROOT_${1//./_}
  echo "${!var:-${CUDA_PREFIX:-/usr/local/cuda-}$1}"
}

cat > "$B/check_edit.py" <<'PY'
#!/usr/bin/env python3
"""The edit is exactly `tcgen05.wait::ld.sync.aligned; ` at the start of 16 store lines per kernel, each storing to the
address register of an earlier tcgen05.ld with no tcgen05.wait::ld, label, bar.sync or ret between (the census)."""
import re, sys
from pathlib import Path

H = Path(sys.argv[1])
WAIT = 'tcgen05.wait::ld.sync.aligned; '


def census(lines):
    pend, sites = [], []
    for i, l in enumerate(lines, 1):
        m = re.search(r'tcgen05\.(ld|st)\.sync\.aligned[^\[]*\[([^\]]+)\]', l)
        if 'tcgen05.wait::ld' in l: pend = [p for p in pend if p[0] != 'ld']
        if 'tcgen05.wait::st' in l: pend = [p for p in pend if p[0] != 'st']
        if re.match(r'\s*\$L__', l) or 'bar.sync' in l or 'ret;' in l: pend = []
        if m:
            k, a = m.group(1), m.group(2).strip()
            if k == 'st' and any(pk == 'ld' and pa == a for pk, pa, _ in pend):
                sites.append(i)
            pend.append((k, a, i))
    return sites


for k in ('fa4-1cta', 'fa4-clc-causal'):
    src = (H / 'src' / f'{k}.ptx').read_text().split('\n')
    edited = (H / 'edited' / f'{k}.ptx').read_text().split('\n')
    sites = census(src)
    if len(src) != len(edited): raise SystemExit(f'{k}: line counts differ')
    changed = [i for i, (a, b) in enumerate(zip(src, edited), 1) if a != b]
    if changed != sites or len(sites) != 16: raise SystemExit(f'{k}: edited lines {changed} are not the census sites {sites}')
    for i in sites:
        a, b = src[i - 1], edited[i - 1]
        if b != a[:1] + WAIT + a[1:] or a[:1] != '\t': raise SystemExit(f'{k}:{i}: not the inserted wait alone')
    if census(edited): raise SystemExit(f'{k}: edited PTX still has unwaited stores')
    print(f'{k}: 16 sites, each `{WAIT.strip()}` alone: {sites}')
PY

cat > "$B/compare.py" <<'PY'
#!/usr/bin/env python3
"""Unedited against edited SASS per kernel, ptxas version and architecture (T1397's method): registers; instruction and NOP
counts; NOPs dropped and branch targets masked, (a) the non-NOP instruction text identical, (b) identical with .reuse also
stripped; (c) the control words (c = hi >> 41: stall c&0xf, yield (c>>4)&1, write SB (c>>5)&7, read SB (c>>8)&7, wait mask
(c>>11)&0x3f) of the aligned non-NOP instructions: how many differ, and in which fields. Else the opcode-count difference."""
import collections, json, re, sys
from pathlib import Path

OUT = Path(sys.argv[1])
VERSIONS, ARCHS, KERNELS = sys.argv[2].split(), sys.argv[3].split(), sys.argv[4].split()


def ins(f):
    out, pend = [], None
    for l in f.read_text().splitlines():
        m = re.match(r'\s+/\*[0-9a-f]{4,}\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/', l)
        if m: pend = re.sub(r'\s+', ' ', m.group(1)); continue
        m2 = re.match(r'\s+/\* (0x[0-9a-f]+) \*/', l)
        if m2 and pend is not None:
            out.append((pend, int(m2.group(1), 16))); pend = None
    return out


def norm(s, reuse):
    s = re.sub(r'\b(BRA|BSSY(?:\.RECONVERGENT)?|CALL\.REL(?:\.NOINC)?|BRX|JMP)\b(.*?)0x[0-9a-f]+', r'\1\2<tgt>', s)
    s = re.sub(r'(BSSY\S* B\d+, )0x[0-9a-f]+', r'\1<tgt>', s)
    return s.replace('.reuse', '') if reuse else s


def ctl(hi):
    c = hi >> 41
    return {'stall': c & 0xf, 'yield': (c >> 4) & 1, 'wsb': (c >> 5) & 7, 'rsb': (c >> 8) & 7, 'wait': (c >> 11) & 0x3f}


def regs(f):
    m = re.findall(r'Used (\d+) registers', f.read_text()) if f.exists() else []
    return int(m[-1]) if m else None


rows, lines = [], []
for k in KERNELS:
    for v in VERSIONS:
        for a in ARCHS:
            tag = f'{k} {v} {a}'
            sa, sb = OUT / 'sass' / f'{k}-src-{v}-{a}.sass', OUT / 'sass' / f'{k}-edited-{v}-{a}.sass'
            if not (sa.exists() and sb.exists()):
                logs = [OUT / 'sass' / f'build-{k}-{s}-{v}-{a}.txt' for s in ('src', 'edited')]
                rcs = [(re.findall(r'^rc=(\d+)$', f.read_text(), re.M) or ['?'])[-1] if f.exists() else None for f in logs]
                why = 'not built (no ptxas)' if rcs == [None, None] else f'ptxas or cuobjdump failed (rc src, edited: {rcs})'
                rows.append({'kernel': k, 'ptxas': v, 'arch': a, 'built': False, 'why': why}); lines.append(f'- {tag}: {why}'); continue
            A, B = ins(sa), ins(sb)
            An, Bn = [x for x in A if not x[0].startswith('NOP')], [x for x in B if not x[0].startswith('NOP')]
            same = len(An) == len(Bn)
            text = same and all(norm(x, False) == norm(y, False) for (x, _), (y, _) in zip(An, Bn))
            text_noreuse = same and all(norm(x, True) == norm(y, True) for (x, _), (y, _) in zip(An, Bn))
            fields, nctl = collections.Counter(), 0
            if same:
                for (_, ha), (_, hb) in zip(An, Bn):
                    ca, cb = ctl(ha), ctl(hb)
                    if ca != cb:
                        nctl += 1; fields.update(f for f in ca if ca[f] != cb[f])
            ops = {}
            if not text:
                oa, ob = collections.Counter(x.split()[0] for x, _ in An), collections.Counter(x.split()[0] for x, _ in Bn)
                ops = {o: ob[o] - oa[o] for o in sorted(set(oa) | set(ob)) if ob[o] != oa[o]}
            r = {'kernel': k, 'ptxas': v, 'arch': a, 'built': True,
                 'regs': [regs(OUT / 'sass' / f'build-{k}-src-{v}-{a}.txt'), regs(OUT / 'sass' / f'build-{k}-edited-{v}-{a}.txt')],
                 'instructions': [len(A), len(B)], 'nops': [len(A) - len(An), len(B) - len(Bn)],
                 'non_nop_text_identical': text, 'identical_without_reuse': text_noreuse,
                 'control_words_differ': nctl if same else None, 'control_fields': dict(fields), 'opcode_diff': ops}
            rows.append(r)
            lines.append(f'- {tag}: regs {r["regs"][0]} -> {r["regs"][1]}, instructions {len(A)} -> {len(B)}, NOPs {r["nops"][0]} -> {r["nops"][1]}, '
                         f'non-NOP text identical {text}, without .reuse {text_noreuse}, control words differing {r["control_words_differ"]} {dict(fields) or ""}'
                         + (f', opcode diff {ops}' if ops else ''))

(OUT / 'result.json').write_text(json.dumps(rows, indent=1) + '\n')
built = [r for r in rows if r['built']]
free = [r for r in built if r['non_nop_text_identical'] and r['control_words_differ'] == 0 and r['regs'][0] == r['regs'][1]]
summary = ['# E-pipe-wld summary', '',
           f'{len(built)} of {len(rows)} kernel/ptxas/architecture pairs built; {len(free)} with the same registers, identical non-NOP SASS text and identical non-NOP control words.', ''] + lines + ['']
(OUT / 'summary.md').write_text('\n'.join(summary))
print('\n'.join(summary))
PY

echo "== check the edit"
python3 -I -B "$B/check_edit.py" "$H"

echo "== compile"
for v in $VERSIONS; do
  r=$(cuda_root "$v")
  if [ ! -x "$r/bin/ptxas" ]; then echo "ptxas $v not found at $r/bin/ptxas: skipped"; continue; fi
  "$r/bin/ptxas" --version | tail -1 || true
  for a in $ARCHS; do
    pids=()
    for k in $KERNELS; do
      for s in src edited; do
        p=$B/$k-$s-$a.ptx
        # The kernels target sm_103a; for another architecture both variants are retargeted alike (`.target` only).
        sed "s/^\.target sm_103a\$/.target $a/" "$H/$s/$k.ptx" > "$p"
        log=$OUT/sass/build-$k-$s-$v-$a.txt
        cub=$B/$k-$s-$v-$a.cubin
        ( rc=0; "$r/bin/ptxas" -v -arch="$a" "$p" -o "$cub" > "$log" 2>&1 || rc=$?
          echo "rc=$rc" >> "$log"
          if [ "$rc" = 0 ]; then "$r/bin/cuobjdump" -sass "$cub" > "$OUT/sass/$k-$s-$v-$a.sass"; fi ) &
        pids+=($!)
      done
    done
    # Wait for these compiles only: a bare `wait` also waits for the `tee` process substitution above, which never exits.
    wait "${pids[@]}"
  done
done
grep -H "rc=" "$OUT"/sass/build-*.txt | grep -v "rc=0" || true

echo "== compare"
python3 -I -B "$B/compare.py" "$OUT" "$VERSIONS" "$ARCHS" "$KERNELS"

echo "== hash inputs and outputs"
(cd "$H" && sha256sum src/*.ptx edited/*.ptx > "$OUT/sha256.txt")
(cd "$OUT" && sha256sum sass/* result.json summary.md >> sha256.txt)
echo "== done $(date); listings, logs, result.json and summary.md are in $OUT"
