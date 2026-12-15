#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda}
ptxas=${PTXAS:-$cuda/bin/ptxas}
cxx=${CXX:-g++}
arch=${CUDA_ARCH:-sm_103a}
case "$arch" in
    sm_100a|sm_103a) ;;
    *) echo "CUDA_ARCH must be sm_100a or sm_103a" >&2; exit 2 ;;
esac
d14_variants=(test-acquire try-acquire test-relaxed)
d40_variants=(0-0-0 0-0-1 0-1-0 0-1-1 1-0-0 1-0-1 1-1-0 1-1-1)
if (( $# > 1 )); then echo "usage: go.sh [all|d14|d40]" >&2; exit 2; fi
case "${1:-all}" in
    all) probes=(d14 d40) ;;
    d14|d40) probes=("$1") ;;
    *) echo "usage: go.sh [all|d14|d40]" >&2; exit 2 ;;
esac

export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"$ptxas" --version

assemble() {
    local probe=$1 target=$2 variant=$3
    shift 3
    local path="$work/$probe-$target-$variant"
    printf '\n== assembly %s %s %s ==\n' "$probe" "$target" "$variant"
    "$cxx" -E -P -x assembler-with-cpp -DTARGET="$target" "$@" "$here/$probe/probe.ptx.in" > "$path.ptx"
    "$ptxas" -v -O3 -arch="$target" "$path.ptx" -o "$path.cubin"
    if [[ -n ${SASS_DIR:-} ]]; then
        mkdir -p "$SASS_DIR"
        cp "$path.ptx" "$path.cubin" "$SASS_DIR/"
        "$cuda/bin/cuobjdump" -sass "$path.cubin" > "$SASS_DIR/${path##*/}.sass"
    fi
}

for target in sm_100a sm_103a; do
    for probe in "${probes[@]}"; do
        case "$probe" in
            d14)
                assemble d14 "$target" test-acquire -DTRY=0 -DSEM=acquire
                assemble d14 "$target" try-acquire -DTRY=1
                assemble d14 "$target" test-relaxed -DTRY=0 -DSEM=relaxed
                ;;
            d40)
                for variant in "${d40_variants[@]}"; do
                    IFS=- read -r reverse extern tail_first <<< "$variant"
                    assemble d40 "$target" "$variant" -DREVERSE="$reverse" -DEXTERN="$extern" -DTAIL_FIRST="$tail_first"
                done
                ;;
        esac
    done
done
if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then exit 0; fi

for probe in "${probes[@]}"; do
    "$cxx" -O2 -std=c++17 -pthread -I"$cuda/include" -I"$here/../common" "$here/$probe/harness.cpp" \
        -o "$work/$probe-harness" -L"$cuda/lib64/stubs" -lcuda
done

status=0
run() {
    local limit=$1 probe=$2 variant=$3 rc=0
    shift 3
    timeout --kill-after=2s "${limit}s" "$work/$probe-harness" "$work/$probe-$arch-$variant.cubin" "$@" || rc=$?
    printf 'probe=%s target=%s variant=%s row_exit=%s\n' "$probe" "$arch" "$variant" "$rc"
    if (( rc != 0 )); then status=1; fi
}

for probe in "${probes[@]}"; do
    case "$probe" in
        d14)
            for mode in "${d14_variants[@]}"; do
                run 30 d14 "$mode" "$mode"
            done
            ;;
        d40)
            for variant in "${d40_variants[@]}"; do
                IFS=- read -r reverse extern tail_first <<< "$variant"
                for context in 1 2; do
                    printf '\n== d40 %s reverse=%s extern=%s tail_first=%s context=%s ==\n' \
                        "$arch" "$reverse" "$extern" "$tail_first" "$context"
                    run 12 d40 "$variant" "$reverse" "$extern" "$tail_first"
                done
            done
            ;;
    esac
done
exit "$status"
