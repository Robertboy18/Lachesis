#!/usr/bin/env bash
# HWDEALLOC1: compile allocator/barrier pairs at -O3 and check their SASS order.
# OUT receives one directory per ptxas release, with the preprocessed PTX, cubin, SASS and checker output.
# Set RUN_RUNTIME=1 to also run the bar.sync/dealloc handoff rows (runtime 1) with the local 160-thread harness.
source "$(dirname "$0")/../common/run.inc"
if [[ "$arch" == sm_90* ]]; then echo 'tcgen05 requires Blackwell'; exit 2; fi
: "${OUT:?Set OUT to a new absolute directory}"
: "${PTXAS_LIST:?Set PTXAS_LIST to ptxas paths, for example the 12.9 and 13.3 binaries}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
mkdir -p "$OUT"

# name op op_number barrier barrier_number fence split calibration tc_work cta_group runtime
# _crossed rows are the calibration (the op written on the wrong side; sass.py must read crossed); _ld and _st rows
# put a tcgen05.ld or st and its wait on the first side just before the barrier (the plain dealloc rows already
# have the readers' last tcgen05.ld and wait::ld there). Runtime rows also run under RUN_RUNTIME=1.
rows=(
    "bar_dealloc dealloc 1 bar 1 0 0 0 0 1 1"
    "bar_dealloc_fenced dealloc 1 bar 1 1 0 0 0 1 0"
    "bar_dealloc_split dealloc 1 bar 1 0 1 0 0 1 0"
    "bar_dealloc_loop dealloc 1 bar 1 0 2 0 0 1 0"
    "bar_dealloc_crossed dealloc 1 bar 1 0 0 1 0 1 1"
    "bar_dealloc_st dealloc 1 bar 1 0 0 0 2 1 0"
    "bar_dealloc_st_fenced dealloc 1 bar 1 1 0 0 2 1 0"
    "cluster_dealloc dealloc 1 cluster 2 0 0 0 0 1 0"
    "cluster_dealloc_fenced dealloc 1 cluster 2 1 0 0 0 1 0"
    "cluster_dealloc_split dealloc 1 cluster 2 0 1 0 0 1 0"
    "cluster_dealloc_loop dealloc 1 cluster 2 0 2 0 0 1 0"
    "cluster_dealloc_crossed dealloc 1 cluster 2 0 0 1 0 1 0"
    "cluster_dealloc_st dealloc 1 cluster 2 0 0 0 2 1 0"
    "cluster_dealloc_st_fenced dealloc 1 cluster 2 1 0 0 2 1 0"
    "mbar_dealloc dealloc 1 mbar 3 0 0 0 0 1 0"
    "mbar_dealloc_fenced dealloc 1 mbar 3 1 0 0 0 1 0"
    "mbar_dealloc_split dealloc 1 mbar 3 0 1 0 0 1 0"
    "mbar_dealloc_loop dealloc 1 mbar 3 0 2 0 0 1 0"
    "mbar_dealloc_crossed dealloc 1 mbar 3 0 0 1 0 1 0"
    "mbar_dealloc_st dealloc 1 mbar 3 0 0 0 2 1 0"
    "mbar_dealloc_st_fenced dealloc 1 mbar 3 1 0 0 2 1 0"
    "bar_alloc alloc 2 bar 1 0 0 0 0 1 0"
    "bar_alloc_fenced alloc 2 bar 1 1 0 0 0 1 0"
    "bar_alloc_split alloc 2 bar 1 0 1 0 0 1 0"
    "bar_alloc_loop alloc 2 bar 1 0 2 0 0 1 0"
    "bar_alloc_crossed alloc 2 bar 1 0 0 1 0 1 0"
    "bar_alloc_ld alloc 2 bar 1 0 0 0 1 1 0"
    "bar_alloc_ld_fenced alloc 2 bar 1 1 0 0 1 1 0"
    "bar_alloc_st alloc 2 bar 1 0 0 0 2 1 0"
    "bar_alloc_st_fenced alloc 2 bar 1 1 0 0 2 1 0"
    "bar_relinquish relinquish 3 bar 1 0 0 0 0 1 0"
    "bar_relinquish_fenced relinquish 3 bar 1 1 0 0 0 1 0"
    "bar_relinquish_split relinquish 3 bar 1 0 1 0 0 1 0"
    "bar_relinquish_loop relinquish 3 bar 1 0 2 0 0 1 0"
    "bar_relinquish_crossed relinquish 3 bar 1 0 0 1 0 1 0"
    "bar_relinquish_ld relinquish 3 bar 1 0 0 0 1 1 0"
    "bar_relinquish_ld_fenced relinquish 3 bar 1 1 0 0 1 1 0"
    "bar_relinquish_st relinquish 3 bar 1 0 0 0 2 1 0"
    "bar_relinquish_st_fenced relinquish 3 bar 1 1 0 0 2 1 0"
)

if [[ -n ${ROWS:-} ]]; then
    kept=()
    for row in "${rows[@]}"; do
        [[ " $ROWS " == *" ${row%% *} "* ]] && kept+=("$row")
    done
    (( ${#kept[@]} )) || { echo "ROWS matches no row" >&2; exit 2; }
    rows=("${kept[@]}")
fi

if [[ ${RUN_RUNTIME:-0} == 1 ]]; then
    SASS_DIR=$OUT build_harness "$here/harness.cpp"
fi

for tool in $PTXAS_LIST; do
    if [[ $tool == jit ]]; then
        if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then
            echo '== skipping jit: ASSEMBLE_ONLY has no driver =='
            continue
        fi
        unset PTXAS
        tag=jit
    else
        PTXAS=$tool
        tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    fi
    [[ -n ${tag:-} ]] || { echo "cannot read ptxas release from $tool" >&2; exit 2; }
    SASS_DIR=$OUT/$tag
    [[ ! -e $SASS_DIR ]] || { echo "two toolchains share the tag $tag" >&2; exit 2; }
    mkdir -p "$SASS_DIR"
    { [[ $tag == jit ]] && echo 'driver JIT' || "$PTXAS" --version; "$cuda/bin/cuobjdump" --version; } > "$SASS_DIR/toolchain.txt"
    for row in "${rows[@]}"; do
        read -r name op op_number barrier barrier_number fence split cal tc_work cg runtime <<< "$row"
        prepare "$name" -DOP="$op_number" -DBARRIER="$barrier_number" -DFENCE="$fence" -DSPLIT="$split" -DCAL="$cal" \
            -DWORK="$tc_work" -DCG="$cg"
        if [[ -s $cubin && -n ${SASS_DIR:-} ]]; then
            "$cuda/bin/cuobjdump" -sass "$cubin" > "$SASS_DIR/${here##*/}-$name.sass"
            args=("$SASS_DIR/${here##*/}-$name.sass" "$op" "$barrier" "$cal" 5)
            python3 -I -B "$here/sass.py" "${args[@]}" > "$SASS_DIR/${here##*/}-$name.order" || status=1
            sed -n '1,2p' "$SASS_DIR/${here##*/}-$name.order"
        fi
        if [[ $runtime == 1 && ${RUN_RUNTIME:-0} == 1 ]]; then
            # Two CTAs per SM and a successor wave make the deallocation handoff observable. Readers hold
            # RUNTIME_HOLD_NS before their last load, warp 0 RUNTIME_WHOLD_NS before the free; harness.cpp says why
            # the calibration needs half the first < the second < the first minus a successor's grant-to-store time.
            run_row "$name" 2 160 "${RUNTIME_BLOCKS:-0}" "${RUNTIME_LAUNCHES:-64}" "${RUNTIME_TRIPS:-1}" \
                "${RUNTIME_HOLD_NS:-20000}" "${RUNTIME_WHOLD_NS:-12000}"
        fi
    done
    # Each fenced row against its pair: the instructions (guard and opcode, in order) the fences change.
    for row in "${rows[@]}"; do
        name=${row%% *}
        base=$SASS_DIR/${here##*/}-${name%_fenced}.sass fenced=$SASS_DIR/${here##*/}-$name.sass
        [[ $name == *_fenced && -s $base && -s $fenced ]] || continue
        diff <(python3 -I -B "$here/sass.py" "$base" opcodes) <(python3 -I -B "$here/sass.py" "$fenced" opcodes) \
            > "${fenced%.sass}.fencediff" || true
        echo "$name: $(grep -c '^[<>]' "${fenced%.sass}.fencediff" || true) opcode lines differ from ${name%_fenced}"
    done
done
exit "$status"
