#!/usr/bin/env bash
# HWALLOC1: does a lane other than ptxas's elected one use a fresh Tensor Memory grant through its own order, and which
# lane stores alloc's base? See README.md. OUT (a new absolute directory) receives, per toolchain,
# OUT/<tag>/tmem-lane-<row>.{ptx,cubin,sass,out,window} and OUT/<tag>/toolchain.txt, the tag being ptxas's full version
# (12.9.86, 13.3.73) or jit. PTXAS_LIST (required) names the toolchains in turn: ptxas paths, or `jit` for the driver's;
# ASSEMBLE_ONLY=1 skips `jit`. Exit 1 if any row exits nonzero.
source "$(dirname "$0")/../common/run.inc"
if [[ "$arch" == sm_90* ]]; then echo 'tcgen05 requires Blackwell'; exit 2; fi
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS and result of every row}"
: "${PTXAS_LIST:?Set PTXAS_LIST to the toolchains, e.g. the 12.9 and 13.x ptxas paths}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
mkdir -p "$OUT"
SASS_DIR=$OUT build_harness "$here/harness.cpp"
quiet="1 256 0 ${QUIET_LAUNCHES:-512} ${QUIET_TRIALS:-256} 0"
load="2 256 ${LOAD_BLOCKS:-1184} ${LOAD_LAUNCHES:-2048} 1 ${HOLD_NS:-20000}"
# name, MODE, ISSUER, LOAD, then the harness's per_sm threads blocks launches trials hold_ns
rows=()
for cond in quiet load; do
    if [[ $cond == quiet ]]; then set -- $quiet; l=0; else set -- $load; l=1; fi
    rows+=(
        "p2_lane5_$cond 0 5 $l $*"
        "p2_lane0_$cond 0 0 $l $*"
        "cal_early_$cond 2 5 $l $*"
        "p3_lane5_$cond 1 5 $l $*"
        "p3_lane0_$cond 1 0 $l $*"
        "cal_free_$cond 6 5 $l $*"
        "s_$cond 3 5 $l $*"
        "s_all_$cond 4 5 $l $*"
        "s_cal_$cond 5 5 $l $*"
    )
done
# ROWS (optional) keeps only the named rows, e.g. ROWS="cal_free_quiet cal_free_load".
if [[ -n ${ROWS:-} ]]; then
    picked=()
    for row in "${rows[@]}"; do [[ " $ROWS " == *" ${row%% *} "* ]] && picked+=("$row"); done
    (( ${#picked[@]} )) || { echo "ROWS matches no row" >&2; exit 2; }
    rows=("${picked[@]}")
fi
for tool in $PTXAS_LIST; do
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
        read -r name mode issuer l per_sm threads blocks launches trials hold <<< "$row"
        prepare "$name" -DMODE="$mode" -DISSUER="$issuer" -DLOAD="$l"
        run_row "$name" "$per_sm" "$threads" "$blocks" "$launches" "$trials" "$hold"
        sass=$SASS_DIR/${here##*/}-$name.sass
        if [[ -s $sass ]]; then
            python3 -I -B "$here/sass.py" "$sass" "$mode" "$issuer" > "${sass%.sass}.window" || status=1
            head -n 3 "${sass%.sass}.window"
        fi
    done
done
exit "$status"
