#!/bin/bash
# tmem-release: build, then run on one visible GPU.
#   run.sh build OUT                         every toolchain's binary, SASS and audit (build.sh), no GPU
#   run.sh cbuild OUT                        the same for consumer.cu (T1522)
#   run.sh crun OUT PROFILE [SCALE] [TC...]  crows.py PROFILE (csmoke, csweep, cstress), as run (T1522)
#   run.sh run OUT PROFILE [SCALE] [TC...]   rows.py PROFILE (smoke, sweep, stress) on each toolchain TC
#                                            (default: 13.3 12.9 13.0 13.1 13.2 jit), one process each, with
#                                            nvidia-smi before and after; jit also dumps the driver's cubin first
# Each launch stops itself after 20 s (exit 124); each process is capped at CAP seconds (default 900).
set -u
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
cmd=${1:?build|run}; out=${2:?OUT}
case $cmd in
build) exec "$here/build.sh" "$out" ;;
cbuild) exec "$here/build.sh" "$out" consumer ;;
crun)
  # consumer.cu (T1522): crows.py PROFILE (csmoke, csweep, cstress) on each toolchain, as run does for test.cu
  prof=${3:?PROFILE}; scale=${4:-1}; shift 4 2>/dev/null || shift $#
  tcs=("$@"); [ ${#tcs[@]} -eq 0 ] && tcs=(13.3 12.9 13.0 13.1 13.2 jit)
  python3 "$here/crows.py" "$prof" "$scale" > "$out/crows-$prof-x$scale.txt"
  smi() { nvidia-smi --query-gpu=index,uuid,memory.used,memory.total,utilization.gpu,driver_version --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:-0}"; }
  for tc in "${tcs[@]}"; do
    log="$out/$prof-x$scale-$tc.txt"
    {
      echo "== tmem-release consumer $prof x$scale toolchain $tc $(date -u +%FT%TZ)"
      echo "smi_before $(smi)"
      if [ "$tc" = jit ] && [ ! -s "$out/c-jit.cubin" ]; then
        "$out/jitdump" "$out/c-jit.ptx" "$out/c-jit.cubin" &&
          /usr/local/cuda-13.3/bin/cuobjdump -sass "$out/c-jit.cubin" > "$out/c-jit.sass" &&
          python3 "$here/caudit.py" "$out/c-jit.sass" jit > "$out/caudit-jit.tsv"
      fi
      t0=$(date +%s)
      timeout --kill-after=5s "${CAP:-900}s" "$out/c-$tc" "$out/crows-$prof-x$scale.txt"
      echo "exit=$? seconds=$(( $(date +%s) - t0 ))"
      echo "smi_after $(smi)"
    } > "$log" 2>&1
    tail -1 "$log"; grep -c '^row ' "$log"
  done ;;
run)
  prof=${3:?PROFILE}; scale=${4:-1}; shift 4 2>/dev/null || shift $#
  tcs=("$@"); [ ${#tcs[@]} -eq 0 ] && tcs=(13.3 12.9 13.0 13.1 13.2 jit)
  python3 "$here/rows.py" "$prof" "$scale" > "$out/rows-$prof-x$scale.txt"
  smi() { nvidia-smi --query-gpu=index,uuid,memory.used,memory.total,utilization.gpu,driver_version --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:-0}"; }
  for tc in "${tcs[@]}"; do
    log="$out/$prof-x$scale-$tc.txt"
    {
      echo "== tmem-release $prof x$scale toolchain $tc $(date -u +%FT%TZ)"
      echo "smi_before $(smi)"
      if [ "$tc" = jit ] && [ ! -s "$out/test-jit.cubin" ]; then
        "$out/jitdump" "$out/test-jit.ptx" "$out/test-jit.cubin" &&
          /usr/local/cuda-13.3/bin/cuobjdump -sass "$out/test-jit.cubin" > "$out/test-jit.sass" &&
          python3 "$here/audit.py" "$out/test-jit.sass" jit > "$out/audit-jit.tsv" &&
          python3 "$here/audit.py" "$out/test-jit.sass" jit --c1 > "$out/audit-c1-jit.tsv"
      fi
      t0=$(date +%s)
      timeout --kill-after=5s "${CAP:-900}s" "$out/test-$tc" "$out/rows-$prof-x$scale.txt"
      echo "exit=$? seconds=$(( $(date +%s) - t0 ))"
      echo "smi_after $(smi)"
    } > "$log" 2>&1
    tail -1 "$log"; grep -c '^row ' "$log"
  done ;;
*) echo "usage: run.sh build|cbuild OUT | run.sh run|crun OUT PROFILE [SCALE] [TC...]"; exit 2 ;;
esac
