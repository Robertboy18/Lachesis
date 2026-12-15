#!/usr/bin/env bash
set -euo pipefail
# CUDA numbers devices in PCI bus order, as nvidia-smi does; nvidia-smi is then addressed by the GPU's bus ID.
export LC_ALL=C CUDA_CACHE_DISABLE=1 CUDA_DISABLE_PTX_JIT=1 CCACHE_DISABLE=1 CUDA_DEVICE_ORDER=PCI_BUS_ID

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo=$(cd -- "$here/../../.." && pwd -P)
rounds=${ROUNDS:-128}
shapes=${SHAPES:-release lpt large}
releases=${RELEASES:-13.3 12.9}
kill_after=${KILL:-600}
arms=(B E H W T X XF)

die() {
    printf 'hwprice4: %s\n' "$*" >&2
    exit 1
}

[[ $rounds =~ ^[1-9][0-9]{1,3}$ && $rounds -ge 32 && $rounds -le 1024 && $((rounds % 2)) == 0 ]] ||
    die 'ROUNDS must be even, from 32 through 1024'
[[ $kill_after =~ ^[1-9][0-9]*$ ]] || die 'KILL must be a positive number of seconds'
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

# ptxas: the first executable found for each release in RELEASES, searched in CUDA_ROOTS, CUDA_HOME, the
# CUDA_PREFIX<release> installations (default /usr/local/cuda-<release>) and PATH.
roots=()
if [[ -n ${CUDA_ROOTS:-} ]]; then
    IFS=: read -r -a roots <<< "$CUDA_ROOTS"
fi
prefix=${CUDA_PREFIX:-/usr/local/cuda-}
roots+=("${CUDA_HOME:-/usr/local/cuda}")
for release in $releases; do roots+=("$prefix$release"); done
IFS=: read -r -a path_dirs <<< "$PATH"
bins=()
for root in "${roots[@]}"; do bins+=("$root/bin"); done
bins+=("${path_dirs[@]}")

disassembler=${CUOBJDUMP:-}
host_cuda=${CUDA_HOME:-}
for bin in "${bins[@]}"; do
    [[ -d ${bin:-.} ]] || continue
    bin=$(cd -- "${bin:-.}" && pwd -P)
    if [[ -z $disassembler && -x $bin/cuobjdump ]]; then disassembler=$bin/cuobjdump; fi
    if [[ -z $host_cuda && -x $bin/ptxas && -f $bin/../include/cuda.h && -f $bin/../lib64/stubs/libcuda.so ]]; then
        host_cuda=$(cd -- "$bin/.." && pwd -P)
    fi
done
# The first ptxas in that order that reports release $1, or nothing.
find_ptxas() {
    local bin version
    for bin in "${bins[@]}"; do
        [[ -x ${bin:-.}/ptxas ]] || continue
        version=$("${bin:-.}/ptxas" --version 2>&1) || continue
        if [[ $version =~ release[[:space:]]+([0-9]+\.[0-9]+), && ${BASH_REMATCH[1]} == "$1" ]]; then
            printf '%s/ptxas\n' "$(cd -- "${bin:-.}" && pwd -P)"
            return
        fi
    done
}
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
python3 -I -B "$here/price.py" prepare "$repo" "$out" "$shapes"

assemble() {
    local arm=$1 dir=$2 rc=0
    "$ptxas" -O3 -v -arch=sm_103a "$out/$arm.ptx" -o "$dir/$arm.cubin" > "$dir/$arm.ptxas.log" 2>&1 || rc=$?
    if (( rc )); then
        printf 'ptxas exit %s\n' "$rc" > "$dir/$arm.status"
    elif [[ -z $dump ]]; then
        echo 'cuobjdump not found' > "$dir/$arm.status"
    else
        "$dump" -sass "$dir/$arm.cubin" > "$dir/$arm.sass" 2> "$dir/$arm.cuobjdump.log" || rc=$?
        if (( rc )); then printf 'cuobjdump exit %s\n' "$rc" > "$dir/$arm.status"; else echo ok > "$dir/$arm.status"; fi
    fi
}

status=0
built=()
index=0
for release in $releases; do
    ptxas=$(find_ptxas "$release")
    if [[ -z $ptxas ]]; then
        printf 'ptxas %s not found: skipped\n' "$release"
        status=1
        continue
    fi
    index=$((index + 1))
    printf -v dir 'tool-%02d' "$index"
    mkdir -- "$dir"
    "$ptxas" --version > "$dir/version.txt" 2>&1
    dump=$disassembler
    if [[ -z ${CUOBJDUMP:-} && -x ${ptxas%/*}/cuobjdump ]]; then dump=${ptxas%/*}/cuobjdump; fi
    printf 'ptxas=%s\ncuobjdump=%s\n' "$ptxas" "${dump:-missing}" > "$dir/tools.txt"
    pids=()
    for arm in "${arms[@]}"; do
        assemble "$arm" "$dir" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid" || status=1; done
    # B and E must build for the tool to be timed; any other arm that fails is left out of its runs.
    failed=()
    for arm in "${arms[@]}"; do
        if [[ $(<"$dir/$arm.status") != ok ]]; then failed+=("$arm"); status=1; fi
    done
    if [[ $(<"$dir/B.status") == ok && $(<"$dir/E.status") == ok ]]; then built+=("$dir"); fi
    if (( ${#failed[@]} )); then built_msg="FAILED: ${failed[*]}"; else built_msg="ok, all ${#arms[@]} arms"; fi
    printf '%s: ptxas %s, builds %s\n' "$dir" "$release" "$built_msg"
done
(( index > 0 )) || die "no ptxas of release $releases found"

# The host runner, built in the preflight too, so that a compile error shows before the GPU run.
host_status='host build failed (check CUDA_HOME and bench.build.log)'
if [[ -n $host_cuda ]] && "${CXX:-g++}" -O2 -std=c++17 -pthread -I"$out" -I"$host_cuda/include" \
    "$here/bench.cpp" -o bench -L"$host_cuda/lib64/stubs" -lcuda > bench.build.log 2>&1; then
    host_status=ok
else
    status=1
fi
echo "host runner: $host_status"

# The timed GPU's clocks and the compute processes on it, appended to $1 under heading $2.
gpu_state() {
    {
        printf '== %s %s\n' "$2" "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
        nvidia-smi -i "$bus" --query-gpu=index,pci.bus_id,clocks.sm,clocks.mem --format=csv
        nvidia-smi -i "$bus" --query-compute-apps=pid,process_name,used_memory --format=csv
    } >> "$1" 2>&1 || true
}

if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    for dir in "${built[@]}"; do
        for shape in $shapes; do
            run=$dir/run-$shape
            mkdir -- "$run"
            timing_status=$host_status
            if [[ $host_status == ok ]]; then
                why=$(busy)
                if [[ -n $why ]]; then
                    timing_status="not timed: GPU $bus: $why"
                    status=1
                else
                    gpu_state "$run/gpu.txt" before
                    # Samples every 500 ms while the bench runs, bounded past the bench's own limit.
                    timeout "$((kill_after + 60))s" nvidia-smi -i "$bus" --format=csv,nounits -lms 500 \
                        --query-gpu=timestamp,clocks.sm,clocks.mem,temperature.gpu,power.draw,clocks_event_reasons.active \
                        > "$run/gpu-samples.csv" 2>&1 &
                    sampler=$!
                    # B first, then E, R (B's cubin as a second module, the A/A control) and every other arm built.
                    pairs=("B=$dir/B.cubin" "E=$dir/E.cubin" "R=$dir/B.cubin")
                    for arm in "${arms[@]:2}"; do
                        if [[ $(<"$dir/$arm.status") == ok ]]; then pairs+=("$arm=$dir/$arm.cubin"); fi
                    done
                    rc=0
                    timeout --kill-after=5s "${kill_after}s" ./bench "$shape" "$run/timing.csv" "$rounds" \
                        "$run/checks.txt" "${pairs[@]}" > "$run/timing.log" 2>&1 || rc=$?
                    kill "$sampler" 2> /dev/null || true
                    wait "$sampler" || true
                    gpu_state "$run/gpu.txt" after
                    case $rc in
                        0) timing_status=ok ;;
                        4 | 5) timing_status=ok; status=1 ;;  # timed; an arm's output differs from B's (4) or B's fails
                                                              # the reference (5): checks.txt
                        *) timing_status="bench exit $rc (timing.log)"; status=1 ;;
                    esac
                fi
            fi
            printf '%s\n' "$timing_status" > "$run/timing.status"
            printf '%s %s: %s\n' "$dir" "$shape" "$timing_status"
        done
    done
fi

python3 -I -B "$here/price.py" summarize "$out" || status=1
find . -path ./tmp -prune -o -type f ! -name sha256.txt -print0 | sort -z | xargs -0 sha256sum > sha256.txt
cat summary.md
exit "$status"
