set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[1]}")" && pwd)
common="$here/../common"
cuda=${CUDA_HOME:-/usr/local/cuda}
arch=${CUDA_ARCH:-sm_103a}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C
status=0
prep_note=

build_harness() {
    if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then
        : "${SASS_DIR:?Set SASS_DIR to retain generated PTX/SASS in ASSEMBLE_ONLY mode}"
        return
    fi
    local source=${1:-$common/harness.cpp}
    "${CXX:-g++}" -O2 -std=c++17 -pthread -I"$cuda/include" -I"$common" "$source" \
        -o "$work/harness" -L"$cuda/lib64/stubs" -lcuda
}

prepare() {
    local name=$1
    shift
    local backend=${PTXAS:-driver-JIT}
    if [[ ${ASSEMBLE_ONLY:-0} == 1 && -z ${PTXAS:-} ]]; then backend=ptx-only; fi
    "${CXX:-g++}" -E -P -x assembler-with-cpp -DTARGET="$arch" "$@" "$here/probe.ptx.in" > "$work/$name.ptx"
    input="$work/$name.ptx"
    cubin="$work/$name.cubin"
    rm -f "$cubin"
    prep_note=
    printf '\n== %s/%s target=%s backend=%s ==\n' "${here##*/}" "$name" "$arch" "$backend"
    if [[ -n ${SASS_DIR:-} ]]; then
        mkdir -p "$SASS_DIR"
        cp "$input" "$SASS_DIR/${here##*/}-$name.ptx"
    fi
    if [[ -n ${PTXAS:-} ]]; then
        "$PTXAS" --version
        "$PTXAS" -O3 -arch="$arch" "$input" -o "$cubin" || { prep_note="ptxas_exit=$?"; echo "$prep_note"; status=1; }
        input=$cubin
    fi
}

run_row() {
    local name=$1 rc=0
    shift
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        if [[ -n $prep_note ]]; then echo "$prep_note"; fi > "$work/$name.out"
        timeout --kill-after=2s 15s "$work/harness" "$input" "$cubin" "$@" >> "$work/$name.out" 2>&1 || rc=$?
        printf 'row_exit=%s\n' "$rc" >> "$work/$name.out"
        cat "$work/$name.out"
        if [[ -n ${SASS_DIR:-} ]]; then cp "$work/$name.out" "$SASS_DIR/${here##*/}-$name.out"; fi
        if (( rc != 0 )); then status=1; fi
    fi
    if [[ -s "$cubin" && -n ${SASS_DIR:-} ]]; then
        "$cuda/bin/cuobjdump" -sass "$cubin" > "$SASS_DIR/${here##*/}-$name.sass"
        cp "$cubin" "$SASS_DIR/${here##*/}-$name.cubin"
    fi
}
