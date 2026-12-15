#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
    echo 'usage: ./run.sh {build|capture|analyze|self-test} OUTPUT_DIR' >&2
    exit 2
fi

mode=$1
out=$(realpath -m -- "$2")
cd -- "$(dirname -- "$0")"
targets=(sm_100a sm_103a)

case "$mode" in
    build)
        ulimit -v 134217728
        mkdir -p -- "$out"
        cuda=${CUDA_BIN:-/usr/local/cuda/bin}
        "$cuda/nvcc" --version | tee "$out/nvcc.txt"
        "$cuda/ptxas" --version | tee "$out/ptxas.txt"
        for target in "${targets[@]}"; do
            timeout 180 "$cuda/nvcc" -O2 -std=c++17 \
                "--generate-code=arch=compute_${target#sm_},code=$target" \
                capture.cu -o "$out/capture-$target"
            timeout 180 "$cuda/cuobjdump" --dump-sass "$out/capture-$target" > "$out/$target.sass"
            timeout 180 "$cuda/cuobjdump" --list-elf "$out/capture-$target" > "$out/$target.elf"
            test "$(grep -E '^arch = ' "$out/$target.sass" | sort -u)" = "arch = $target"
            test "$(grep -cE '\bMUFU\.TANH\b' "$out/$target.sass")" = 1
            timeout 180 "$cuda/cuobjdump" --list-ptx "$out/capture-$target" > "$out/$target.ptx-list" 2>&1 || true
            grep -q 'No PTX file found to extract from' "$out/$target.ptx-list"
        done
        timeout 180 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic -fopenmp \
            analyze.cc -lmpfr -lgmp -o "$out/analyze"
        ;;
    capture)
        (
            status=0
            for target in "${targets[@]}"; do
                for pass in 1 2; do
                    date -Iseconds
                    echo "target=$target pass=$pass"
                    if timeout 600 "$out/capture-$target" "$pass" "$out/$target.$pass.u32le"; then
                        continue
                    fi
                    echo "capture failed: target=$target pass=$pass" >&2
                    status=1
                done
            done
            exit "$status"
        ) 2>&1 | tee "$out/capture.txt"
        ;;
    analyze)
        ulimit -v 134217728
        export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16}
        status=0
        for target in "${targets[@]}"; do
            if ! timeout 1800 "$out/analyze" "$out/$target.1.u32le" "$out/$target.2.u32le" \
                2>&1 | tee "$out/$target.results.txt"; then
                status=1
            fi
        done
        exit "$status"
        ;;
    self-test)
        ulimit -v 134217728
        timeout 180 "$out/analyze" --self-test
        ;;
    *)
        echo "unknown mode: $mode" >&2
        exit 2
        ;;
esac
