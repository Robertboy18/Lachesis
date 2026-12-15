#!/usr/bin/env bash
# HWXCTA1: does a bi-directional proxy fence in one CTA order another CTA's async access? See ../common/README.md.
# OUT (a new absolute directory) receives, per toolchain, OUT/<tag>/xcta-proxy-<row>.{ptx,cubin,sass,out,audit} and
# OUT/<tag>/toolchain.txt, the tag being ptxas's full version (13.3.73) or jit. PTXAS_LIST names the toolchains in turn:
# ptxas paths, or `jit` for the driver's (default $PTXAS, else jit); ASSEMBLE_ONLY=1 skips `jit`. CTAS (default 0: every
# SM, rounded down to even), TRIALS (64) and LAUNCHES (256) size each row. Exit 1 if any row exits nonzero or its SASS
# check is not PASS.
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS, result and SASS check of every row}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
mkdir -p "$OUT"
SASS_DIR=$OUT build_harness "$here/harness.cpp"
# name, DIR (0 exit, 1 entry), FENCE (0 none, 1 the peer's: the question, 2 the actor's own: the control), HAND (the
# handoff; 0: no fence and no wait), MATCH (odd trials a delay arm), FLOOD (warps 1-3 flood shared stores), REL (a
# relaxed handoff, no membar). audit.py reads the same six numbers. rq_entry and rbare_entry carry their own matched
# delay arms (the peer's fence lengthens rq's round trip). Each pair below runs the same actor code (fence placement
# aside): its actor windows' opcode sequences (audit.py's actor_ops line) must be equal.
pairs=("q_exit bare_exit" "q_entry bare_entry" "rq_entry rbare_entry")
rows=(
    "cal_exit 0 0 0 0 0 0"
    "q_exit 0 1 1 0 0 0"
    "ctl_exit 0 2 1 0 0 0"
    "bare_exit 0 0 1 0 0 0"
    "cal_entry 1 0 0 0 1 0"
    "q_entry 1 1 1 0 1 0"
    "ctl_entry 1 2 1 0 1 0"
    "bare_entry 1 0 1 0 1 0"
    "match_entry 1 1 1 1 1 0"
    "rq_entry 1 1 1 1 1 1"
    "rctl_entry 1 2 1 0 1 1"
    "rbare_entry 1 0 1 1 1 1"
)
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
        read -r name dir fence hand match flood rel <<< "$row"
        prepare "$name" -DDIR="$dir" -DFENCE="$fence" -DHAND="$hand" -DMATCH="$match" -DFLOOD="$flood" -DREL="$rel"
        base=$SASS_DIR/${here##*/}-$name
        run_row "$name" "${CTAS:-0}" "${TRIALS:-64}" "${LAUNCHES:-256}" "$match" > "$work/$name.log" 2>&1
        cat "$work/$name.log"
        if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then cp "$work/$name.log" "$base.out"; fi
        if [[ -s $base.sass ]]; then
            rc=0
            python3 -I -B "$here/audit.py" "$base.sass" "$dir" "$fence" "$hand" "$match" "$flood" "$rel" \
                > "$base.audit" || rc=$?
            head -n 1 "$base.audit"
            if (( rc != 0 )); then status=1; fi
        else
            echo "sass_check=UNDECIDED no SASS"
            status=1
        fi
    done
    for pair in "${pairs[@]}"; do
        read -r a b <<< "$pair"
        ops() { grep -m 1 '^actor_ops' "$SASS_DIR/${here##*/}-$1.audit" 2>/dev/null; }
        if [[ -n $(ops "$a") && $(ops "$a") == $(ops "$b") ]]; then
            echo "actor_code $a $b same"
        else
            echo "actor_code $a $b DIFFER (compare the two .audit listings)"
            status=1
        fi
    done
done
exit "$status"
