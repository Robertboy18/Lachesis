#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES] | lit OUT GPU
#   build: test.cu with nvcc/ptxas 13.3, 12.9, 13.0, 13.1, 13.2 for sm_$ARCH (default 103a, the B300; ARCH=90a for the
#          H200) and as compute_$ARCH PTX for the driver's JIT (JITNVCC's front end, default nvcc 13.3): OUT/test-<tool>,
#          OUT/test-<tool>.sass per offline build, OUT/test-jit.ptx; each ptxas on probe.ptx (OUT/probe-<tool>.sass) and on
#          probe-arrive.ptx (its messages in OUT/build.txt); OUT/audit.txt (audit.py). No GPU.
#   run:   the driver's JIT on test-jit.ptx, probe.ptx and probe-arrive.ptx (OUT/jit.txt, OUT/test-jit.sass,
#          OUT/probe-jit.sass); then every kq, km and ko row of every build (or the rows ROWS names, each a filter of test's),
#          each row its own process (LAUNCHES per row,
#          default 16) under a 300 s kill, a vector-add sanity run after any row that does not exit 0: OUT/run-<tool>.txt.
#          OUT/gpu-<time>.txt: the GPU's state and how many other compute processes it holds (time slices pause a CTA).
#   lit:   the literal rows, one launch each (lit_both, lit_mix, lit_mix3; then hang_lone, the sure hang, with the first
#          build only), each under the program's 10 s watchdog and a 60 s kill, each followed by a vector-add sanity run
#          and nvidia-smi: OUT/lit-<tool>.txt. After the first lit_ row that does not exit 0, every later lit_ row is skipped
#          (the barrier-1 SASS is the same in every build: audit.txt). Run last.
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
ARCH=${ARCH:-103a}
NVB=$(dirname "${JITNVCC:-/usr/local/cuda-13.3/bin/nvcc}")
export CUDA_MODULE_LOADING=EAGER
cd "$D"   # sources by relative path, so no output names our directories
if [ "$MODE" = build ]; then
  sed "s/sm_103a/sm_$ARCH/" probe.ptx > "$OUT/probe.ptx"; sed "s/sm_103a/sm_$ARCH/" probe-arrive.ptx > "$OUT/probe-arrive.ptx"
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_$ARCH,code=compute_$ARCH"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=sm_$ARCH"; fi
    { echo "== test $t: $nv -O3 -std=c++17 $gc -o test-$t test.cu -lcuda"; $nv --version | tail -2
      $nv -O3 -std=c++17 $gc -o "$OUT/test-$t" test.cu -lcuda 2>&1 || echo "build test $t failed"
      if [ $t != jit ]; then
        pt=$(dirname $nv)/ptxas
        echo "== probe $t: ptxas -arch=sm_$ARCH probe.ptx"; (cd "$OUT" && $pt -arch=sm_$ARCH probe.ptx -o probe-$t.cubin 2>&1; echo "exit $?")
        echo "== probe-arrive $t: ptxas -arch=sm_$ARCH probe-arrive.ptx"; (cd "$OUT" && $pt -arch=sm_$ARCH probe-arrive.ptx -o probe-arrive-$t.cubin 2>&1; echo "exit $?")
      fi; } > "$OUT/build-$t.txt"
    if [ $t != jit ]; then $NVB/cuobjdump -sass "$OUT/test-$t" > "$OUT/test-$t.sass" 2>&1; [ -s "$OUT/probe-$t.cubin" ] && $NVB/cuobjdump -sass "$OUT/probe-$t.cubin" > "$OUT/probe-$t.sass" 2>&1
    else $NVB/cuobjdump -ptx "$OUT/test-$t" > "$OUT/test-$t.ptx" 2>&1; fi
  ) & done; wait
  cat "$OUT"/build-*.txt > "$OUT/build.txt"; rm -f "$OUT"/build-*.txt
  python3 audit.py "$OUT"/test-*.sass "$OUT"/probe-*.sass > "$OUT/audit.txt" 2>&1; tail -1 "$OUT/audit.txt"
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-16}; first=$(echo $TOOLS | awk '{print $1}')
  { nvidia-smi -i $G --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv
    u=$(nvidia-smi -i $G --query-gpu=uuid --format=csv,noheader)
    echo "other_compute_processes=$(nvidia-smi --query-compute-apps=gpu_uuid --format=csv,noheader | grep -c "$u")"; } > "$OUT/gpu-$(date +%H%M%S).txt"
  if [[ " $TOOLS " == *" jit "* && -s "$OUT/test-jit.ptx" ]]; then
    sed -n '/^\.version/,$p' "$OUT/test-jit.ptx" > "$OUT/jit-in.ptx"
    { for p in jit-in probe probe-arrive; do echo "== jit $p.ptx"; (cd "$OUT" && CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./test-$first jit $p.ptx $p-jit.cubin); echo "exit $?"; done; } > "$OUT/jit.txt" 2>&1
    [ -s "$OUT/jit-in-jit.cubin" ] && $NVB/cuobjdump -sass "$OUT/jit-in-jit.cubin" > "$OUT/test-jit.sass"
    [ -s "$OUT/probe-jit.cubin" ] && $NVB/cuobjdump -sass "$OUT/probe-jit.cubin" > "$OUT/probe-jit.sass"
    python3 audit.py "$OUT"/test-*.sass "$OUT"/probe-*.sass > "$OUT/audit.txt" 2>&1
  fi
  rows=${ROWS:-$(grep -oE 'R[QMO]\("[a-z0-9_]+"' test.cu | sed -E 's/R[QMO]\("//; s/"$//')}
  for t in $TOOLS; do
    [ -x "$OUT/test-$t" ] || continue
    { date +%T; for r in $rows; do CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 300 "$OUT/test-$t" $L $r; e=$?; echo "exit $r $e"
        if [ $e != 0 ]; then CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" sanity; echo "sanity exit $?"; fi; done; date +%T; } > "$OUT/run-$t.txt" 2>&1
  done
elif [ "$MODE" = lit ]; then
  G=$3; first=$(echo $TOOLS | awk '{print $1}'); hung=
  for t in $TOOLS; do
    [ -x "$OUT/test-$t" ] || continue
    rs="lit_both_w2 lit_mix_w2 lit_mix3_w3"
    [ $t = $first ] && rs="$rs hang_lone_w2"   # the sure hang once, with the first build
    for r in $rs; do
      if [ -n "$hung" ] && [ $r != hang_lone_w2 ]; then echo "skipped $r: $hung failed" >> "$OUT/lit-$t.txt"; continue; fi
      { date +%T; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" 1 $r; e=$?; echo "exit $r $e"
        [ $e != 0 ] && [ $r != hang_lone_w2 ] && hung="$t $r (exit $e)"
        CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" sanity; echo "sanity exit $?"
        nvidia-smi -i $G --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; date +%T; } >> "$OUT/lit-$t.txt" 2>&1
    done
  done
fi
