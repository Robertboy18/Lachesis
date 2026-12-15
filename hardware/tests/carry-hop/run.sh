#!/usr/bin/env bash
# CARRYDSN1: does a completion carry the fill its issuer observed complete (K), beyond delay? See ../common/README.md.
# OUT (a new absolute directory) receives, per toolchain, OUT/<tag>/carry-hop-<row>.{ptx,cubin,sass,out,audit} and
# OUT/<tag>/toolchain.txt, the tag being ptxas's full version (13.3.73) or jit. PTXAS_LIST names the toolchains in turn: ptxas paths, or `jit` for the driver's (default
# $PTXAS, else jit); ASSEMBLE_ONLY=1 skips `jit`. Exit 1 if any row exits nonzero or its SASS check is not PASS.
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS, result and SASS check of every row}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
mkdir -p "$OUT"
SASS_DIR=$OUT build_harness "$here/harness.cpp"
# name, MODE, MATCH, cluster, delay, then the SASS check's expectations (audit.py): the try-waits between W0's issue and
# W1's (- when rank 0 issues no W1) and where the hop's signal lies against its FULL wait.
rows=(
    "cal_mma 3 0 1 0 1 before"
    "observed 7 0 1 0 1 none"
    "q_mma 0 0 1 0 1 after"
    "q_empty 1 0 1 0 1 after"
    "q_bulk 2 0 1 0 1 after"
    "cal_match 3 1 1 0 1 before"
    "match_mma 0 1 1 0 1 after"
    "match_empty 1 1 1 0 1 after"
    "cal_xcta 6 0 2 0 - before"
    "q_xcta 5 0 2 0 - after"
)
# The fixed delay rows: W1 issued DELAY cycles after W0's issue with nothing observed (the hop still runs).
for d in ${DELAYS:-2000 4000 8000 16000}; do rows+=("delay$d 4 0 1 $d 0 after"); done
for tool in ${PTXAS_LIST:-${PTXAS:-jit}}; do
    if [[ $tool == jit ]]; then
        if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then
            printf '\n== skipping jit: ASSEMBLE_ONLY has no driver ==\n'
            continue
        fi
        unset PTXAS
        tag=jit
    else
        PTXAS=$tool
        tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    fi
    SASS_DIR=$OUT/${tag:?cannot read the release of $tool}
    if [[ -e $SASS_DIR ]]; then
        echo "two toolchains share the tag $tag" >&2
        exit 2
    fi
    mkdir -p "$SASS_DIR"
    { [[ $tag == jit ]] && echo "driver JIT (version in each row's device line)" || "$PTXAS" --version
      "$cuda/bin/cuobjdump" --version; } > "$SASS_DIR/toolchain.txt"
    for row in "${rows[@]}"; do
        read -r name mode match cluster delay waits hop <<< "$row"
        prepare "$name" -DMODE="$mode" -DMATCH="$match"
        run_row "$name" 0 "${TRIALS:-64}" "${LAUNCHES:-128}" "$delay" "$cluster" "$match"
        sass=$SASS_DIR/${here##*/}-$name.sass
        if [[ -s $sass ]]; then
            rc=0
            python3 -I -B "$here/audit.py" "$sass" "$waits" "$hop" "$match" > "${sass%.sass}.audit" || rc=$?
            head -n 1 "${sass%.sass}.audit"
            if (( rc != 0 )); then status=1; fi
        else
            echo "sass_check=UNDECIDED no SASS"
            status=1
        fi
    done
done
exit "$status"
