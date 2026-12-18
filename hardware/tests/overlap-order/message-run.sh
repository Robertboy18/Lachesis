#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if (( $# < 3 )); then
    echo "usage: $0 build OUT ARCH [--timed] [--fences] | jit OUT ARCH | run OUT ARCH BACKEND SEED" >&2
    exit 2
fi
mode=$1
mkdir -p "$2"
out=$(cd "$2" && pwd)/$3
arch=$3
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
mkdir -p "$out"/{tmp,cache}
export TMPDIR="$out/tmp" CUDA_CACHE_PATH="$out/cache" LC_ALL=C
audit() {
    "$cuda/bin/nvdisasm" -g -hex "$1/message.cubin" > "$1/message.sass"
    python3 -B "$here/message-audit.py" "$1/message.sass" > "$1/audit.txt" || { grep BAD "$1/audit.txt"; exit 1; }
    tail -1 "$1/audit.txt"
}
case "$mode" in
    build)
        python3 -B "$here/message-probes.py" "$arch" "$out" "${@:4}"
        "${CXX:-g++}" -O2 -Wall -Wextra -Werror -std=c++17 -I"$cuda/include" -I"$here/../common" \
            "$here/message-harness.cpp" -L"$cuda/lib64/stubs" -lcuda -o "$out/harness"
        for version in ${VERSIONS:-12.9 13.3}; do
            mkdir -p "$out/$version"
            "${CUDA_PREFIX:-/usr/local/cuda}-$version/bin/ptxas" -lineinfo -O3 -arch="$arch" "$out/message.ptx" \
                -o "$out/$version/message.cubin"
            audit "$out/$version"
        done
        ;;
    jit)
        mkdir -p "$out/jit"
        "$out/harness" jit "$out/message.ptx" "$out/jit/message.cubin"
        audit "$out/jit"
        ;;
    run)
        backend="$out/${4:?give a CUDA version or jit}"
        test -s "$backend/audit.txt"
        timeout "${TIMEOUT_SECONDS:-900}" "$out/harness" "$backend/message.cubin" "$out/rows.txt" "$out/plan.txt" "${5:?give a seed}" \
            |& tee "$backend/run.txt"
        ;;
    *) echo "Unknown mode $mode" >&2; exit 2 ;;
esac
