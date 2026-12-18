#!/usr/bin/env bash
# Build test.cu with each toolchain, save its SASS and the MMA and commit lines, then run every mode, one per process.
#   CUDA_VISIBLE_DEVICES=<the one GPU you hold on the agent-bus board> ./run.sh /abs/new/dir    (or OUT=/abs/new/dir ./run.sh)
#   ASSEMBLE_ONLY=1 builds and audits the SASS without touching a GPU.
#   TOOLCHAINS (default "/usr/local/cuda-13.3 /usr/local/cuda-12.9"): CUDA homes, built and run in turn.
# Output: $OUT/ptxas-<version>/{toolchain.txt,build.txt,test,test.sass,sass-excerpt.txt,<mode>.txt}.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-${OUT:-}}
[[ -n $OUT && $OUT == /* ]] || { echo 'give OUT, an absolute directory outside the repository' >&2; exit 2; }
repo=$(git -C "$here" rev-parse --show-toplevel 2>/dev/null) && repo=$(realpath "$repo")
out=$(realpath -m "$OUT")
if [[ -n ${repo:-} && ( $out == "$repo" || $out == "$repo"/* ) ]]; then echo 'OUT must lie outside the repository' >&2; exit 2; fi
if [[ ${ASSEMBLE_ONLY:-0} != 1 && -z ${CUDA_VISIBLE_DEVICES:-} ]]; then
  echo 'set CUDA_VISIBLE_DEVICES to the one GPU you hold; this script never chooses one' >&2; exit 2
fi
mkdir -p "$out"
status=0
for tc in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  ver=$("$tc/bin/ptxas" --version | sed -n 's/.*V\([0-9][0-9.]*\).*/\1/p' | tail -1)
  d=$out/ptxas-$ver
  mkdir -p "$d"
  { "$tc/bin/ptxas" --version; echo "nvcc $tc/bin/nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a"; } > "$d/toolchain.txt"
  if ! ( ulimit -v 134217728; timeout 600 "$tc/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a \
         -o "$d/test" "$here/test.cu" ) > "$d/build.txt" 2>&1; then
    echo "ptxas $ver: build failed, see $d/build.txt"; status=1; continue
  fi
  "$tc/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
  # The audit: probe<2> holds exactly one UTCQMMA.2CTA and one UTCBAR.2CTA.MULTICAST and no one-CTA form;
  # probe<1> exactly one UTCQMMA and one UTCBAR, neither .2CTA.
  grep -E 'Function :|UTC[A-Z0-9_.]*MMA|UTCBAR' "$d/test.sass" | sed 's/^ *//; s/ *\/\* 0x[0-9a-f]* \*\/ *$//' > "$d/sass-excerpt.txt"
  audit=$(awk '/Function :/ { f = ($0 ~ /probeILi2E/) ? 2 : ($0 ~ /probeILi1E/) ? 1 : 0; next }
    f && /UTC[A-Z0-9_.]*MMA/ { if ($0 ~ /UTCQMMA\.2CTA /) m2[f]++; else if ($0 ~ /UTCQMMA /) m1[f]++; else other++ }
    f && /UTCBAR/ { if ($0 ~ /UTCBAR\.2CTA\.MULTICAST /) b2[f]++; else if ($0 ~ /UTCBAR /) b1[f]++; else other++ }
    END { ok = m2[2] == 1 && b2[2] == 1 && m1[2] + b1[2] == 0 && m1[1] == 1 && b1[1] == 1 && m2[1] + b2[1] == 0 && other + 0 == 0
          print "sass_check=" (ok ? "PASS" : "FAIL") " probe<2>: UTCQMMA.2CTA " m2[2] + 0 ", UTCBAR.2CTA.MULTICAST " b2[2] + 0 \
                "; probe<1>: UTCQMMA " m1[1] + 0 ", UTCBAR " b1[1] + 0 "; other forms " other + 0 }' "$d/test.sass")
  echo "$audit" >> "$d/sass-excerpt.txt"
  echo "ptxas $ver: built; $audit"
  [[ $audit == sass_check=PASS* ]] || status=1
  [[ ${ASSEMBLE_ONLY:-0} == 1 ]] && continue
  for m in $("$d/test" --list); do
    timeout 180 "$d/test" "$m" > "$d/$m.txt" 2>&1
    rc=$?
    echo "exit $rc" >> "$d/$m.txt"
    echo "ptxas $ver: $(grep -m1 '^VERDICT' "$d/$m.txt" || echo "VERDICT $m NONE (exit $rc)")"
  done
done
exit $status
