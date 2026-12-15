#!/bin/bash
# usage: verdicts.sh PROGDIR OUT.tsv [TIME_S] — the checker's full verdict on every litmus file, 28 at once by default (PAR), leaving room for a helper, each under
# ulimit -v 128 GB and a wall-clock cap; the checker is never rebuilt for this job.
set -u
dir=$1; out=$2; t=${3:-120}
chk=${EVTCHK:?set EVTCHK to the checker binary}
ls "$dir"/*.litmus | xargs -P ${PAR:-28} -I{} bash -c 'ulimit -v 128000000; f={}; n=$(basename $f .litmus); r=$(timeout -k 10 $(( '"$t"' + 60 )) '"$chk"' --full --time '"$t"' $f 2>&1 | tr "\n" " "); echo -e "$n\t$?\t$r"' > "$out.tmp"
sort "$out.tmp" > "$out"; rm -f "$out.tmp"
