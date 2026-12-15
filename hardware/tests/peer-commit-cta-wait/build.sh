#!/usr/bin/env bash
# Build test.cu with one toolkit and keep the PTX, cubin and SASS: build.sh <out-dir>; CUDA_HOME selects nvcc and ptxas, NVFLAGS adds flags (e.g. -DNPADS=32).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
arch=${CUDA_ARCH:-sm_103a}
out=${1:?usage: build.sh <out-dir>}
mkdir -p "$out"
"$cuda/bin/ptxas" --version | tail -1 > "$out/ptxas.version"
echo "NVFLAGS=${NVFLAGS:-}" > "$out/flags.txt"
"$cuda/bin/nvcc" -O3 -std=c++17 ${NVFLAGS:-} -gencode arch=compute_${arch#sm_},code=$arch -lineinfo -keep -keep-dir "$out" -o "$out/test" "$here/test.cu" > "$out/build.log" 2>&1
"$cuda/bin/cuobjdump" -sass "$out/test" > "$out/test.sass"
find "$out" -maxdepth 1 \( -name '*.ii' -o -name '*.cudafe*' -o -name '*.fatbin*' -o -name '*.module_id' -o -name '*.reg.c' -o -name '*.stub.c' -o -name '*.o' \) -delete
echo "built $out/test with $(cat "$out/ptxas.version") ${NVFLAGS:-}"
