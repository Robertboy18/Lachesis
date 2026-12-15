#!/bin/bash
# usage: guard.sh PROGDIR VERDICTS.tsv OUT.tsv [TIME_S] — for every file whose verdict says "outcome forbidden", the
# same program with every read `_` and no `final` line, which must be admitted (a `reads` line of the wrong length
# would otherwise read as forbidden: Search.outcome gives none). Same caps as verdicts.sh.
set -u
dir=$1; ver=$2; out=$3; t=${4:-120}
chk=${EVTCHK:?set EVTCHK to the checker binary}
g=$(mktemp -d "${TMPDIR:-/tmp}/guard.XXXXXX")
awk -F'\t' '$6 ~ /outcome forbidden/ {print $1}' "$ver" | while read -r n; do
  python3 -c '
import sys, re
src = open(sys.argv[1]).read().split("\n")
out = []
for l in src:
    m = re.match(r"^reads (\d+) (.*)$", l)
    out.append(f"reads {m.group(1)} " + " ".join("_" for _ in m.group(2).split()) if m else l)
print("\n".join(l for l in out if not l.startswith("final ")))' "$dir/$n.litmus" > "$g/$n.litmus"
done
ls "$g"/*.litmus 2>/dev/null | xargs -r -P ${PAR:-28} -I{} bash -c 'ulimit -v 128000000; f={}; n=$(basename $f .litmus); r=$(timeout -k 10 $(( '"$t"' + 60 )) '"$chk"' --time '"$t"' $f 2>&1 | tr "\n" " "); echo -e "$n\t$?\t$r"' | sort > "$out"
mv "$g" "$HOME/.Trash/guard-$(basename "$g")" 2>/dev/null || true
