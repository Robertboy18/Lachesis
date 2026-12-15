#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if (( $# < 3 )); then
    echo "usage: $0 build|jit|run OUT ARCH [BACKEND [ROW_PREFIX]]" >&2
    exit 2
fi
mode=$1
mkdir -p "$2"
out=$(cd "$2" && pwd)/$3
arch=$3
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
versions=${VERSIONS:-'12.9 13.0 13.1 13.2 13.3'}
mkdir -p "$out"/{tmp,cache}
export TMPDIR="$out/tmp" CUDA_CACHE_PATH="$out/cache" LC_ALL=C
limit=${TIMEOUT_SECONDS:-180}
if (( limit < 180 )); then
    echo 'TIMEOUT_SECONDS must be at least 180' >&2
    exit 2
fi
audit() {
    timeout "$limit" "$cuda/bin/nvdisasm" -g -hex "$1/overlap.cubin" > "$1/overlap.sass"
    python3 -B "$here/audit.py" "$1/overlap.sass" "$out/rows.txt" "$1/audit.txt" | tee "$1/audit-summary.txt"
}
case "$mode" in
    build)
        python3 -B "$here/probes.py" "$arch" "$out"
        timeout "$limit" "${CXX:-g++}" -O2 -Wall -Wextra -Werror -std=c++17 -I"$cuda/include" -I"$here/../common" \
            "$here/harness.cpp" -L"$cuda/lib64/stubs" -lcuda -o "$out/harness"
        for version in $versions; do
            backend="$out/$version"
            ptxas="${CUDA_PREFIX:-/usr/local/cuda}-$version/bin/ptxas"
            mkdir -p "$backend"
            "$ptxas" --version | tee "$backend/build.txt"
            { time timeout "$limit" "$ptxas" -lineinfo -O3 -arch="$arch" "$out/overlap.ptx" \
                -o "$backend/overlap.cubin"; } 2>&1 | tee -a "$backend/build.txt"
            audit "$backend"
        done
        ;;
    jit)
        mkdir -p "$out/jit"
        timeout "$limit" "$out/harness" jit "$out/overlap.ptx" "$out/jit/overlap.cubin" 2>&1 | tee "$out/jit/build.txt"
        audit "$out/jit"
        ;;
    run)
        backend="$out/${4:?give a CUDA version or jit}"
        test -s "$backend/audit.txt"
        prefix=${5:-}
        timeout "$limit" "$out/harness" "$backend/overlap.cubin" "$out/rows.txt" "${REPETITIONS:-64}" "$prefix" \
            |& tee "$backend/run${prefix:+-$prefix}.txt"
        ;;
    *) echo "Unknown mode $mode" >&2; exit 2 ;;
esac
