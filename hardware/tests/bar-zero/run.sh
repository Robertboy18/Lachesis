#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES] | lit OUT GPU
#   build: test.cu with nvcc/ptxas 13.3, 12.9, 13.0, 13.1, 13.2 for sm_103a and as compute_103a PTX for the driver's JIT
#          (nvcc 13.3's front end): OUT/test-<tool>, OUT/test-<tool>.sass, OUT/test-jit.ptx; each ptxas on probe.ptx
#          (a literal count of 48) and probe-ok.ptx (a literal 96, register counts; messages and barrier SASS in OUT/build.txt); OUT/audit.txt (audit.py). No GPU.
#   run:   the driver's JIT on test-jit.ptx and probe.ptx (OUT/jit.txt, OUT/test-jit.sass); then every kq, km and ko row of
#          every build in test.cu's order (or the rows ROWS names), each row its own process (LAUNCHES per row, default 16)
#          under a 300 s kill, a vector-add sanity run after any row that does not exit 0: appended to OUT/run-<tool>.txt.
#          OUT/gpu-<time>.txt: the GPU's state and how many other compute processes it holds.
#   lit:   the kl rows (or the ones LIT names), one launch each, under the program's 10 s watchdog and a 60 s kill, each followed by a vector-add
#          sanity run and nvidia-smi: OUT/lit-<tool>.txt; hang_lone_w2 (the sure hang) with the first build only; a row
#          that hangs under the first build is skipped under the others (one SASS per row: audit.txt). Run last.
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
NVB=/usr/local/cuda-13.3/bin
export CUDA_MODULE_LOADING=EAGER
cd "$D"   # sources by relative path, so no output names our directories
if [ "$MODE" = build ]; then
  cp probe.ptx probe-ok.ptx "$OUT/"
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_103a,code=compute_103a"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_103a,code=sm_103a"; fi
    { echo "== test $t: nvcc -O3 -std=c++17 $gc -o test-$t test.cu -lcuda"; $nv --version | tail -2
      $nv -O3 -std=c++17 $gc -o "$OUT/test-$t" test.cu -lcuda 2>&1 || echo "build test $t failed"
      if [ $t != jit ]; then
        echo "== probe $t: ptxas -arch=sm_103a probe.ptx"; (cd "$OUT" && $(dirname $nv)/ptxas -arch=sm_103a probe.ptx -o probe-$t.cubin 2>&1; echo "exit $?")
        echo "== probe-ok $t: ptxas -arch=sm_103a probe-ok.ptx"; (cd "$OUT" && $(dirname $nv)/ptxas -arch=sm_103a probe-ok.ptx -o probe-ok-$t.cubin 2>&1; echo "exit $?"; $NVB/cuobjdump -sass probe-ok-$t.cubin | grep -E "Function|BAR")
      fi; } > "$OUT/build-$t.txt"
    if [ $t != jit ]; then $NVB/cuobjdump -sass "$OUT/test-$t" > "$OUT/test-$t.sass" 2>&1
    else $NVB/cuobjdump -ptx "$OUT/test-$t" > "$OUT/test-$t.ptx" 2>&1; fi
  ) & done; wait
  cat "$OUT"/build-*.txt > "$OUT/build.txt"; rm -f "$OUT"/build-*.txt
  python3 audit.py "$OUT"/test-*.sass > "$OUT/audit.txt" 2>&1; tail -1 "$OUT/audit.txt"
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-16}; first=$(echo $TOOLS | awk '{print $1}')
  { nvidia-smi -i $G --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv
    u=$(nvidia-smi -i $G --query-gpu=uuid --format=csv,noheader)
    echo "other_compute_processes=$(nvidia-smi --query-compute-apps=gpu_uuid --format=csv,noheader | grep -c "$u")"; } > "$OUT/gpu-$(date +%H%M%S).txt"
  if [[ " $TOOLS " == *" jit "* && -s "$OUT/test-jit.ptx" ]]; then
    sed -n '/^\.version/,$p' "$OUT/test-jit.ptx" > "$OUT/jit-in.ptx"
    { for p in jit-in probe; do echo "== jit $p.ptx"; (cd "$OUT" && CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./test-$first jit $p.ptx $p-jit.cubin); echo "exit $?"; done; } > "$OUT/jit.txt" 2>&1
    [ -s "$OUT/jit-in-jit.cubin" ] && $NVB/cuobjdump -sass "$OUT/jit-in-jit.cubin" > "$OUT/test-jit.sass"
    python3 audit.py "$OUT"/test-*.sass > "$OUT/audit.txt" 2>&1
  fi
  rows=${ROWS:-$(grep -oE 'R[QMO]\("[a-z0-9_]+", L_[A-Z0-9]+, L_[A-Z0-9]+' test.cu | sed -E 's/^(R[QMO])\("([a-z0-9_]+)".*/\1 \2/' | while read m n; do if [ $m = RM ]; then echo ${n}_g ${n}_s; else echo $n; fi; done)}
  for t in $TOOLS; do
    [ -x "$OUT/test-$t" ] || continue
    { date +%T; for r in $rows; do CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 300 "$OUT/test-$t" $L $r; e=$?; echo "exit $r $e"
        if [ $e != 0 ]; then CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" sanity; echo "sanity exit $?"; fi; done; date +%T; } >> "$OUT/run-$t.txt" 2>&1
  done
elif [ "$MODE" = lit ]; then
  G=$3; first=$(echo $TOOLS | awk '{print $1}'); hung=" "
  for t in $TOOLS; do
    [ -x "$OUT/test-$t" ] || continue
    rs=${LIT:-"lit_rb64_w2 lit_rb0_w2 c48_w2 c96_w2 c96lit_w2"}
    [ $t = $first ] && [ -z "${LIT:-}" ] && rs="$rs hang_lone_w2"
    for r in $rs; do
      if [[ "$hung" == *" $r "* ]]; then echo "skipped $r: it hung under $first" >> "$OUT/lit-$t.txt"; continue; fi
      { date +%T; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" 1 $r; e=$?; echo "exit $r $e"
        CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" sanity; echo "sanity exit $?"
        nvidia-smi -i $G --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; date +%T; } >> "$OUT/lit-$t.txt" 2>&1
      if [ $t = $first ] && grep -q "^row $r .*HANG" "$OUT/lit-$t.txt"; then hung="$hung$r "; fi
    done
  done
fi
