#!/bin/bash
# fa4-adv: inputs built to bring FA4's one-CTA kernel close to its proved output bound, term by term, and their exact
# predicted outputs. Read the record's README (hardware/b300-2026-12-14/T1554/README.md) first.
# usage: F=<dir> go.sh build              construct, sim (CPU), probe (nvcc) into $F/build
#        F=<dir> go.sh inputs             write every construction's inputs to $F/inputs/<name>/ (T1552's file: layout)
#        F=<dir> go.sh approx <round>     list the approximate instructions' inputs not yet measured to $F/probe/in<round>.tsv
#        F=<dir> go.sh probe <round>      measure them on the GPU the board gave: $F/probe/out<round>.tsv (seconds)
#        F=<dir> go.sh predict            simulate every row with the measured table, run T1552's check.cpp on the words
# Then run the same inputs through T1552's harness: OUT=$F/run hardware/tests/fa4-error/go.sh build|run|check configs.txt
# with configs.txt's paths under $F/inputs.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
: "${F:?set F}"
export LC_ALL=C
names="abs floor lfloor okappa lkappa len-k8192-p7 len-k32768-p7 len-k131072-p7 len-k1048576-p1"
table() { cat "$F"/probe/out*.tsv 2>/dev/null || true; }
case ${1:-} in
build)
    mkdir -p "$F/build"
    flags=(-O2 -march=native -ffp-contract=off -std=c++17 -pthread)
    g++ "${flags[@]}" "$here/construct.cpp" -o "$F/build/construct"
    g++ "${flags[@]}" "$here/sim.cpp" -o "$F/build/sim"
    "$cuda/bin/nvcc" -O2 -arch=sm_103a "$here/probe.cu" -o "$F/build/probe"
    (cd "$here" && sha256sum fa4sim.hpp sim.cpp construct.cpp probe.cu lanes.py go.sh) > "$F/build/sources.sha256"
    ;;
inputs)
    mkdir -p "$F/inputs"
    for n in abs floor lfloor okappa lkappa; do "$F/build/construct" $n "$F/inputs/$n"; done
    for s in 8192:7 32768:7 131072:7 1048576:1; do
        "$F/build/construct" len "$F/inputs/len-k${s%:*}-p${s#*:}" "${s%:*}" "${s#*:}"
    done
    ;;
approx)
    r=${2:?round}; mkdir -p "$F/probe"; table > "$F/probe/table.tsv"
    for n in $names; do SIM_APPROX=$F/probe/table.tsv "$F/build/sim" inputs "$F/inputs/$n" "$F/probe/in$r-$n.tsv" 32 > /dev/null; done
    cat "$F"/probe/in$r-*.tsv | sort -u > "$F/probe/all$r.tsv"
    awk '{print $1" "$2}' "$F/probe/table.tsv" | sort -u | comm -23 "$F/probe/all$r.tsv" - > "$F/probe/in$r.tsv"
    wc -l < "$F/probe/in$r.tsv"   # 0: every input the rows reach is measured
    ;;
probe)
    r=${2:?round}; "$F/build/probe" "$F/probe/in$r.tsv" "$F/probe/out$r.tsv"
    ;;
predict)
    table > "$F/probe/table.tsv"
    for n in $names; do
        mkdir -p "$F/pred/$n"
        "$F/build/sim" predict "$F/inputs/$n" "$F/pred/$n" 32 "$F/probe/table.tsv" > "$F/pred/$n/sim.out"
        ( ulimit -v $((128 * 1024 * 1024)); "${CHECK:-$F/run/build/check}" "$F/pred/$n" 32 > "$F/pred/$n/check.out" 2>&1 )
        echo "$n: $(cat "$F/pred/$n/sim.out") $(grep -E '^(o|lse)_ratio_max=' "$F/pred/$n/check.out" | tr '\n' ' ')"
    done
    ;;
*)
    echo "usage: F=<dir> $0 build | inputs | approx <round> | probe <round> | predict" >&2
    exit 2
    ;;
esac
