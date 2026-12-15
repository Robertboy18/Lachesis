#!/usr/bin/env bash
set -euo pipefail
# CUDA numbers devices in PCI bus order, as nvidia-smi does; nvidia-smi is then addressed by the GPU's bus ID.
export LC_ALL=C CUDA_CACHE_DISABLE=1 CUDA_DISABLE_PTX_JIT=1 CCACHE_DISABLE=1 CUDA_DEVICE_ORDER=PCI_BUS_ID

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo=$(cd -- "$here/../../.." && pwd -P)
rounds=${ROUNDS:-32}
launches=${BATCH:-32}

die() {
    printf 'e-reacquire: %s\n' "$*" >&2
    exit 1
}

[[ $rounds =~ ^[1-9][0-9]{1,2}$ && $rounds -ge 32 && $rounds -le 512 && $((rounds % 2)) == 0 ]] ||
    die 'ROUNDS must be even, from 32 through 512'
[[ $launches =~ ^[1-9][0-9]{0,2}$ && $launches -le 128 ]] || die 'BATCH must be 1 through 128'
# Why the GPU is not free for timing (compute processes on it), or nothing.
busy() {
    local apps
    if ! apps=$(nvidia-smi --query-compute-apps=pid --format=csv,noheader -i "$bus"); then
        echo 'nvidia-smi cannot list its processes'
    elif [[ -n $apps ]]; then
        echo "processes $(paste -sd, - <<< "$apps") run on it"
    fi
}
# The GPU to time on, unless ASSEMBLE_ONLY=1: the first one CUDA_VISIBLE_DEVICES names, by its PCI bus ID.
bus=
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    [[ -n ${CUDA_VISIBLE_DEVICES:-} ]] ||
        die 'CUDA_VISIBLE_DEVICES is unset or empty: set it to the GPU to time on (ASSEMBLE_ONLY=1 needs none)'
    bus=$(nvidia-smi --query-gpu=pci.bus_id --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES%%,*}") || bus=
    [[ $bus =~ ^[0-9A-Fa-f]+:[0-9A-Fa-f]+:[0-9A-Fa-f]+\.[0-9A-Fa-f]+$ ]] ||
        die "nvidia-smi gives no bus ID for GPU ${CUDA_VISIBLE_DEVICES%%,*}"
    why=$(busy)
    [[ -z $why ]] || die "GPU $bus: $why"
fi

roots=()
if [[ -n ${CUDA_ROOTS:-} ]]; then
    IFS=: read -r -a roots <<< "$CUDA_ROOTS"
fi
prefix=${CUDA_PREFIX:-/usr/local/cuda-}
roots+=("${CUDA_HOME:-/usr/local/cuda}" "${prefix}12.9" "${prefix}"13.*)
IFS=: read -r -a path_dirs <<< "$PATH"
bins=()
for root in "${roots[@]}"; do bins+=("$root/bin"); done
bins+=("${path_dirs[@]}")

tools=()
disassembler=${CUOBJDUMP:-}
host_cuda=${CUDA_HOME:-}
for bin in "${bins[@]}"; do
    [[ -d ${bin:-.} ]] || continue
    bin=$(cd -- "${bin:-.}" && pwd -P)
    if [[ -z $disassembler && -x $bin/cuobjdump ]]; then disassembler=$bin/cuobjdump; fi
    [[ -x $bin/ptxas ]] || continue
    if [[ -z $host_cuda && -f $bin/../include/cuda.h && -f $bin/../lib64/stubs/libcuda.so ]]; then
        host_cuda=$(cd -- "$bin/.." && pwd -P)
    fi
    duplicate=0
    for tool in "${tools[@]}"; do
        if [[ $bin/ptxas -ef $tool ]]; then duplicate=1; break; fi
    done
    if (( ! duplicate )); then tools+=("$bin/ptxas"); fi
done
if [[ -n $host_cuda ]]; then host_cuda=$(cd -- "$host_cuda" && pwd -P); fi
if [[ -n $disassembler ]]; then
    disassembler=$(command -v -- "$disassembler") || die 'CUOBJDUMP is not executable'
    disassembler=$(cd -- "$(dirname -- "$disassembler")" && pwd -P)/$(basename -- "$disassembler")
fi

if [[ -n ${OUT:-} ]]; then
    mkdir -- "$OUT" || die 'OUT must name a new directory with an existing parent'
else
    OUT=$(mktemp -d "$here/out.XXXXXXXX")
fi
cd -- "$OUT"
out=$PWD
echo "Results: $out"
mkdir tmp
export TMPDIR="$out/tmp" TMP="$out/tmp" TEMP="$out/tmp" XDG_CACHE_HOME="$out/tmp"
python3 -I -B "$here/price.py" prepare "$repo" "$out"

assemble() {
    local input=$1 pair=$2 arm=$3 rc=0
    "$ptxas" -O3 -v -arch=sm_103a "$input" -o "$pair/$arm.cubin" > "$pair/$arm.ptxas.log" 2>&1 || rc=$?
    if (( rc )); then
        printf 'ptxas exit %s\n' "$rc" > "$pair/$arm.status"
    elif [[ -z $dump ]]; then
        echo 'cuobjdump not found' > "$pair/$arm.status"
    else
        "$dump" -sass "$pair/$arm.cubin" > "$pair/$arm.sass" 2> "$pair/$arm.cuobjdump.log" || rc=$?
        if (( rc )); then
            printf 'cuobjdump exit %s\n' "$rc" > "$pair/$arm.status"
        else
            echo ok > "$pair/$arm.status"
        fi
    fi
}

assemble_pair() {
    local version=$1 kernel=$2 pair=$dir/ptx$1/$2 arm input pid
    local pids=()
    mkdir -p -- "$pair"
    for arm in baseline edited; do
        input=$out/$kernel-$arm.ptx
        if [[ $version == 8.8 ]]; then
            sed 's/^\.version 9\.0$/.version 8.8/' "$input" > "$pair/$arm.ptx"
            input=$pair/$arm.ptx
        fi
        assemble "$input" "$pair" "$arm" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do
        if ! wait "$pid"; then status=1; fi
    done
}

build_list=()
status=0
index=0
for ptxas in "${tools[@]}"; do
    if ! version=$("$ptxas" --version 2>&1); then
        printf 'Cannot identify ptxas %s: %s\n' "$ptxas" "$version" >&2
        status=1
        continue
    fi
    [[ $version =~ release[[:space:]]+(12\.9|13\.[0-9]+), ]] || continue
    release=${BASH_REMATCH[1]}
    index=$((index + 1))
    printf -v dir 'tool-%02d' "$index"
    mkdir -- "$dir"
    printf '%s\n' "$version" > "$dir/version.txt"
    dump=$disassembler
    if [[ -z ${CUOBJDUMP:-} && -x ${ptxas%/*}/cuobjdump ]]; then dump=${ptxas%/*}/cuobjdump; fi
    printf 'ptxas=%s\ncuobjdump=%s\n' "$ptxas" "${dump:-missing}" > "$dir/tools.txt"
    for kernel in stock twin; do
        assemble_pair 9.0 "$kernel"
        pair=$dir/ptx9.0/$kernel
        if [[ $release == 12.9 ]] &&
            grep -qF 'Unsupported .version 9.0' "$pair/baseline.ptxas.log" &&
            grep -qF 'Unsupported .version 9.0' "$pair/edited.ptxas.log"; then
            assemble_pair 8.8 "$kernel"
            pair=$dir/ptx8.8/$kernel
        fi
        if [[ $(<"$pair/baseline.status") == ok && $(<"$pair/edited.status") == ok ]]; then
            build_list+=("$pair")
        else
            status=1
        fi
    done
done

if (( index == 0 )); then die 'no ptxas 12.9 or 13.x found'; fi
host_status='not requested (ASSEMBLE_ONLY=1)'
if [[ ${ASSEMBLE_ONLY:-0} != 1 && ${#build_list[@]} -gt 0 ]]; then
    if [[ -n $host_cuda ]] && "${CXX:-g++}" -O2 -std=c++17 -pthread -I"$out" -I"$host_cuda/include" \
        "$here/bench.cpp" -o bench -L"$host_cuda/lib64/stubs" -lcuda > bench.build.log 2>&1; then
        host_status=ok
    else
        status=1
        host_status='host build failed (check CUDA_HOME and bench.build.log)'
    fi
fi
# The timed GPU's clocks and the compute processes on it, appended to $1 under heading $2; timing.log gives the PCI bus
# ID of the device the bench opened, to check against this one.
gpu_state() {
    {
        printf '== %s %s\n' "$2" "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
        nvidia-smi -i "$bus" --query-gpu=index,pci.bus_id,clocks.sm,clocks.mem --format=csv
        nvidia-smi -i "$bus" --query-compute-apps=pid,process_name,used_memory --format=csv
    } >> "$1" 2>&1 || true
}

for pair in "${build_list[@]}"; do
    timing_status=$host_status
    if [[ $host_status == ok ]]; then
        why=$(busy)
        if [[ -n $why ]]; then
            timing_status="not timed: GPU $bus: $why"
            status=1
        else
            kernel=${pair##*/}
            gpu_state "$pair/gpu.txt" before
            # Samples every 500 ms while the bench runs; price.py reads those covering the timed rounds.
            # Bounded by its own timeout (past the bench's 122 s), so it ends even if this script dies first.
            timeout 180s nvidia-smi -i "$bus" --format=csv,nounits -lms 500 \
                --query-gpu=timestamp,clocks.sm,clocks.mem,temperature.gpu,power.draw,clocks_event_reasons.active \
                > "$pair/gpu-samples.csv" 2>&1 &
            sampler=$!
            timeout --kill-after=2s 120s ./bench "$kernel" "$pair/baseline.cubin" "$pair/edited.cubin" \
                "$kernel.params" "$pair/timing.csv" "$rounds" "$launches" > "$pair/timing.log" 2>&1 &
            pid=$!
            wait "$pid" || { timing_status="bench exit $?"; status=1; }
            kill "$sampler" 2> /dev/null || true
            wait "$sampler" || true
            gpu_state "$pair/gpu.txt" after
        fi
    fi
    printf '%s\n' "$timing_status" > "$pair/timing.status"
done

python3 -I -B "$here/price.py" summarize "$out" "$rounds" "$launches" || status=1
find . -path ./tmp -prune -o -type f ! -name sha256.txt -print0 | sort -z | xargs -0 sha256sum > sha256.txt
cat summary.md
exit "$status"
