#!/usr/bin/env bash
set -euo pipefail

die() { echo "gluon-chain: $*" >&2; exit 1; }

here=$(cd -- "$(dirname -- "$0")" && pwd -P)
[[ $# == 0 || ( $# == 1 && $1 == --cpu-dry-run ) ]] || die "usage: run.sh [--cpu-dry-run]"
: "${OUT:?set OUT to a new output directory}"
mkdir -- "$OUT" || die "OUT must be unused and have an existing parent"
OUT=$(cd -- "$OUT" && pwd -P)
export LC_ALL=C

watchdog=$(command -v timeout || command -v gtimeout) || die "GNU timeout required"
build=("$watchdog" -k 5 "${BUILD_TIMEOUT:-180}")
measure=("$watchdog" -k 5 "${RUN_TIMEOUT:-300}")
python=("${PYTHON:-python3}" -B)
host=("${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -I"$OUT" "$here/harness.cpp")

"${build[@]}" "${python[@]}" "$here/report.py" prepare "$OUT"
if [[ $# == 1 ]]; then
    "${build[@]}" "${host[@]}" -DGLUON_CPU_ONLY -o "$OUT/harness"
    {
        "${measure[@]}" "$OUT/harness" "$OUT/inputs.bin" "$OUT/model.bin"
        "${measure[@]}" "${python[@]}" "$here/report.py" dry-check "$OUT"
    } | tee "$OUT/cpu.results"
    exit
fi

cuda133=${CUDA_ROOT_13_3:-/usr/local/cuda-13.3}
cuda134=${CUDA_ROOT_13_4:-/usr/local/cuda-13.4}
cuda=${CUDA_HOME:-$cuda134}
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    : "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to your allocated B300}"
    export CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_MODULE_LOADING=EAGER CUDA_CACHE_DISABLE=1
    "${build[@]}" "${host[@]}" -I"$cuda/include" -L"$cuda/lib64/stubs" -lcuda -o "$OUT/harness" \
        > "$OUT/host.build" 2>&1 || { cat "$OUT/host.build" >&2; die "CUDA driver harness build failed"; }
fi

tool_version() {
    local tool=$1 version=$2 info
    info=$("${build[@]}" "$tool" --version) || return 1
    printf '%s\n' "$info" | tee -a "$OUT/$tag.versions"
    grep -Fq "release $version," <<< "$info"
}

launch_corpus() {
    local root=$1 version=$2 tool="$1/bin/ptxas" dump="$1/bin/cuobjdump"
    tool_version "$tool" "$version" > "$OUT/$tag.build" 2>&1 || return 1
    "${build[@]}" "$tool" -O3 -arch=sm_103a "$OUT/kernel.ptx" -o "$OUT/$tag.cubin" \
        >> "$OUT/$tag.build" 2>&1 || return 1
    "${build[@]}" "$dump" --dump-sass "$OUT/$tag.cubin" > "$OUT/$tag.sass" 2> "$OUT/$tag.dump.log" || return 1
    if ! "${build[@]}" "${python[@]}" "$here/audit.py" "$OUT/$tag.sass" > "$OUT/$tag.audit" 2>&1; then
        cat "$OUT/$tag.audit" >&2
        status=1
    fi
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        "${measure[@]}" "$OUT/harness" "$OUT/inputs.bin" "$OUT/$tag.cubin" "$OUT/$tag.actual.bin" \
            > "$OUT/$tag.launch.log" 2>&1 || return 1
        tags+=("$tag")
    fi
}

part_c() {
    local version=$1 nvcc="$2/bin/nvcc"
    tool_version "$nvcc" "$version" > "$OUT/$tag.part-c.build" 2>&1 || return 1
    "${build[@]}" "$nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a \
        "$here/group2-f8-chain.cu" -o "$OUT/$tag.part-c" >> "$OUT/$tag.part-c.build" 2>&1 || return 1
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        "${measure[@]}" "$OUT/$tag.part-c" --part-c > "$OUT/$tag.part-c.out.txt" 2>&1 || return 1
        grep -Eq '^tcgen05-group2-f8-chain on .*B300.* \(cc 10\.3\)' "$OUT/$tag.part-c.out.txt" &&
            grep -Eq 'selfcheck chain variant=[01] mismatches=0' "$OUT/$tag.part-c.out.txt" &&
            grep -Eq '^VERDICT_C (PER_INSTRUCTION_|FUSED_ACROSS_|OTHER)' "$OUT/$tag.part-c.out.txt" &&
            ! grep -Eq '^VERDICT (TIMEOUT|CUDA)' "$OUT/$tag.part-c.out.txt"
    fi
}

status=0
tags=()
for version in 13.3 13.4; do
    tag=ptxas-$version
    root=$cuda133
    [[ $version == 13.3 ]] || root=$cuda134
    if ! launch_corpus "$root" "$version"; then
        echo "$tag corpus setup or launch failed (see $OUT/$tag.*)" >&2
        status=1
    fi
    if ! part_c "$version" "$root"; then
        echo "$tag Part C setup or launch failed (see $OUT/$tag.part-c.*)" >&2
        status=1
    fi
done

if [[ ${tags[0]+x} ]]; then
    "${measure[@]}" "${python[@]}" "$here/report.py" compare "$OUT" "${tags[@]}" | tee "$OUT/compare.results" || status=1
fi
exit "$status"
