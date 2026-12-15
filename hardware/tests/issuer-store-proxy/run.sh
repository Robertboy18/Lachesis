#!/usr/bin/env bash
# issuer-store-proxy (B300, sm_103a). OUT: a new absolute directory. CUDA_HOME (default /usr/local/cuda-13.3).
# ASSEMBLE_ONLY=1 builds and dumps SASS without the GPU; otherwise CUDA_VISIBLE_DEVICES selects one device.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:?Set OUT to a new absolute directory}
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
mkdir -p "$out"
"$cuda/bin/nvcc" --version | tail -2 > "$out/nvcc.version"
"$cuda/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -keep -keep-dir "$out" "$here/test.cu" -o "$out/test"
"$cuda/bin/cuobjdump" -sass "$out/test" > "$out/test.sass"
[ "${ASSEMBLE_ONLY:-0}" = 1 ] && exit 0
nvidia-smi --query-gpu=index,name,compute_mode,memory.used,utilization.gpu --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:?}" > "$out/gpu.txt" || true
rc=0
{ date; "$out/test" || rc=$?; echo "rc=$rc"; date; } > "$out/out.txt" 2>&1
cat "$out/out.txt"
