#!/usr/bin/env bash
set -euo pipefail

die() { echo "tstore-fence: $*" >&2; exit 1; }

H=$(cd -- "$(dirname -- "$0")" && pwd -P)
[[ $# == 0 || ( $# == 1 && $1 == --cpu-dry-run ) ]] || die "usage: run.sh [--cpu-dry-run]"
: "${OUT:?set OUT to a new output directory}"
mkdir -- "$OUT" || die "OUT must name a new directory with an existing parent"
OUT=$(cd -- "$OUT" && pwd -P)
build_timeout=(timeout -k 5 "${BUILD_TIMEOUT:-180}")
launches=${LAUNCHES:-1024}
ctas=${CTAS:-296}

python3 -B "$H/probe.py" "$OUT"
host=("${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -pthread "$H/harness.cpp" -o "$OUT/harness")
if [[ $# == 1 ]]; then
    "${build_timeout[@]}" "${host[@]}" -DTSTORE_CPU_ONLY
    "${build_timeout[@]}" "$OUT/harness" "$OUT/rows.tsv" "$launches" "$ctas" | tee "$OUT/cpu.results"
    exit
fi

cuda133=${CUDA_ROOT_13_3:-/usr/local/cuda-13.3}
cuda129=${CUDA_ROOT_12_9:-/usr/local/cuda-12.9}
cuda_home=${CUDA_HOME:-$cuda133}
dump=${CUOBJDUMP:-$cuda_home/bin/cuobjdump}
[[ -x $dump ]] || die "cuobjdump missing at $dump"
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    : "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to the allocated B300}"
    [[ -f $cuda_home/include/cuda.h ]] || die "cuda.h missing under $cuda_home/include"
    export CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_MODULE_LOADING=EAGER CUDA_CACHE_DISABLE=1
    "${build_timeout[@]}" "${host[@]}" -I"$cuda_home/include" -L"$cuda_home/lib64/stubs" -lcuda
    "${build_timeout[@]}" nvidia-smi -i "${CUDA_VISIBLE_DEVICES%%,*}" \
        --query-gpu=index,uuid,name,driver_version --format=csv,noheader > "$OUT/device.txt" 2>&1 || true
fi

status=0
audit() {
    local tag=$1 cubin=$OUT/$1.cubin
    if ! "${build_timeout[@]}" "$dump" --dump-sass "$cubin" > "$OUT/$tag.sass" 2>&1; then
        echo "build=$tag sass=failed (see $OUT/$tag.sass)"
        status=1
        return
    fi
    if ! "${build_timeout[@]}" python3 -B "$H/sass_sites.py" "$OUT/$tag.sass" > "$OUT/$tag.sites"; then
        status=1
    fi
    printf 'build=%s ' "$tag"
    tail -n 1 "$OUT/$tag.sites"
    cat <<EOF
Manual SASS check for $tag in $OUT/$tag.sass and $OUT/$tag.sites
  Trace SR_TID.X through compares, predicate negation, branches and warp masks to every FENCE.VIEW.ASYNC.S and its preceding MEMBAR if present. Only expected_prefill_fence_tid may execute the setup fence. Only expected_probe_fence_tid may execute the second fence, on the named side of barrier 0. 'none' means the second fence must be absent.
  In issuer spins and the timed issuer fence, follow barrier 0 to the separate-word LDS, the predicate branch consuming its result, and then the start clock. Verify the branch cannot reach that clock before the load returns.
  In each timed fence check that the start clock precedes the full fence lowering and that an executed instruction before the stop clock waits on the view fence's scoreboard. In the high SASS word h, the write scoreboard is (h >> 46) & 7 and the wait mask is (h >> 52) & 63. Confirm the matching spin preserves the same clock gates and trailing wait without the proxy fence. Check dispatch waits and the full tensor-store wait before grading a candidate. See README.md for acceptance details.
EOF
}

measure() {
    local tag=$1 image=$2 rc=0
    {
        echo "build=$tag image=$image"
        timeout -k 5 "${RUN_TIMEOUT:-1200}" "$OUT/harness" "$OUT/rows.tsv" "$launches" "$ctas" \
            "$image" "$OUT/$tag.cubin" || rc=$?
        echo "build=$tag exit=$rc"
        return "$rc"
    } 2>&1 | tee "$OUT/$tag.results"
}

for version in 12.9 13.3; do
    tag=ptxas-$version
    root=$cuda129
    [[ $version != 13.3 ]] || root=$cuda133
    ptxas=$root/bin/ptxas
    if [[ ! -x $ptxas ]]; then
        echo "build=$tag ptxas=missing path=$ptxas" | tee "$OUT/$tag.build"
        [[ $version != 13.3 ]] || status=1
        continue
    fi
    rc=0
    {
        "$ptxas" --version
        "${build_timeout[@]}" "$ptxas" -O3 -arch=sm_103a "$OUT/probe.ptx" -o "$OUT/$tag.cubin" || rc=$?
        echo "exit=$rc"
    } > "$OUT/$tag.build" 2>&1
    if (( rc != 0 )); then
        echo "build=$tag ptxas=failed exit=$rc (see $OUT/$tag.build)"
        # 12.9 is conditional on the assembler accepting this PTX.
        if [[ $version == 13.3 ]] || ! grep -Eq 'ptxas.*(error|fatal)' "$OUT/$tag.build"; then
            status=1
        fi
        continue
    fi
    audit "$tag"
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        measure "$tag" "$OUT/$tag.cubin" || status=1
    fi
done

if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    measure jit "$OUT/probe.ptx" || status=1
    if [[ -s $OUT/jit.cubin ]]; then
        audit jit
    else
        status=1
    fi
fi
exit "$status"
