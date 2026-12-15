#!/bin/bash
# run.sh build OUT | jit OUT GPU | run OUT GPU [LAUNCHES]
#   build: gen.py's qasm.h, then test.cu with nvcc/ptxas 13.3, 12.9, 13.0, 13.1, 13.2 for sm_103a and as compute_103a PTX
#          for the driver's JIT (nvcc 13.3's front end): OUT/test-<tool>, OUT/test-<tool>.sass, OUT/test-jit.ptx; probe.cu
#          (compile only) with each ptxas and as PTX: OUT/probe-<tool>.sass, OUT/probe-jit.ptx; litmus.ptx (the litmus
#          program) with each ptxas: OUT/litmus-<tool>.sass; OUT/audit.txt (audit.py over all). No GPU.
#   jit:   the driver's JIT on test.cu's and probe.cu's PTX and on litmus.ptx (OUT/jit.txt, OUT/<name>-jit.sass), then the
#          audit again.
#   run:   jit, then every row of every build, each row its own process (LAUNCHES per row, default 16) under a 300 s
#          kill, a vector-add sanity run after any row that does not exit 0: OUT/run-<tool>.txt; OUT/gpu-<time>.txt: the
#          GPU's state before.
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
NVB=/usr/local/cuda-13.3/bin
export CUDA_MODULE_LOADING=EAGER
cd "$D"   # sources by relative path, so no output names our directories
first=$(echo $TOOLS | awk '{print $1}')
jit() {   # through OUT/test-<first>'s jit mode on GPU G
  sed -n '/^\.version/,$p' "$OUT/test-jit.ptx" > "$OUT/jit-in.ptx"; cp litmus.ptx "$OUT/litmus.ptx"; : > "$OUT/jit.txt"
  for k in jit-in:test probe-jit:probe litmus:litmus; do i=${k%%:*}; o=${k##*:}
    { echo "== jit $i.ptx"; (cd "$OUT" && CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./test-$first jit $i.ptx $o-jit.cubin); echo "exit $?"; } >> "$OUT/jit.txt" 2>&1
    [ -s "$OUT/$o-jit.cubin" ] && $NVB/cuobjdump -sass "$OUT/$o-jit.cubin" > "$OUT/$o-jit.sass"
  done
  python3 audit.py "$OUT"/test-*.sass "$OUT"/probe-*.sass "$OUT"/litmus-*.sass > "$OUT/audit.txt" 2>&1; tail -2 "$OUT/audit.txt"
}
if [ "$MODE" = build ]; then
  python3 gen.py
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_103a,code=compute_103a"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_103a,code=sm_103a"; fi
    { echo "== test $t: nvcc -O3 -std=c++17 $gc -o test-$t test.cu -lcuda"; $nv --version | tail -2
      $nv -O3 -std=c++17 $gc -o "$OUT/test-$t" test.cu -lcuda 2>&1 || echo "build test $t failed"
      if [ $t != jit ]; then echo "== probe $t: nvcc -O3 -std=c++17 $gc -cubin -o probe-$t.cubin probe.cu"
        $nv -O3 -std=c++17 $gc -cubin -o "$OUT/probe-$t.cubin" probe.cu 2>&1 || echo "build probe $t failed"
        echo "== litmus $t: ptxas -arch=sm_103a -O3 -o litmus-$t.cubin litmus.ptx"
        /usr/local/cuda-$t/bin/ptxas -arch=sm_103a -O3 -o "$OUT/litmus-$t.cubin" litmus.ptx 2>&1 || echo "build litmus $t failed"
      else echo "== probe jit: nvcc -O3 -std=c++17 -arch=compute_103a -ptx -o probe-jit.ptx probe.cu"
        $nv -O3 -std=c++17 -arch=compute_103a -ptx -o "$OUT/probe-jit.ptx" probe.cu 2>&1 || echo "build probe jit failed"; fi; } > "$OUT/build-$t.txt"
    if [ $t != jit ]; then for k in probe litmus; do $NVB/cuobjdump -sass "$OUT/$k-$t.cubin" > "$OUT/$k-$t.sass" 2>&1; done
      $NVB/cuobjdump -sass "$OUT/test-$t" > "$OUT/test-$t.sass" 2>&1
    else $NVB/cuobjdump -ptx "$OUT/test-$t" > "$OUT/test-$t.ptx" 2>&1; fi
  ) & done; wait
  cat "$OUT"/build-*.txt > "$OUT/build.txt"; rm -f "$OUT"/build-*.txt
  python3 audit.py "$OUT"/test-*.sass "$OUT"/probe-*.sass "$OUT"/litmus-*.sass > "$OUT/audit.txt" 2>&1; tail -2 "$OUT/audit.txt"
elif [ "$MODE" = jit ]; then
  G=$3; jit
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-16}
  { nvidia-smi -i $G --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv
    u=$(nvidia-smi -i $G --query-gpu=uuid --format=csv,noheader)
    echo "other_compute_processes=$(nvidia-smi --query-compute-apps=gpu_uuid --format=csv,noheader | grep -c "$u")"; } > "$OUT/gpu-$(date +%H%M%S).txt"
  [[ " $TOOLS " == *" jit "* ]] && jit
  rows=${ROWS:-$("$OUT/test-$first" list)}
  for t in $TOOLS; do
    [ -x "$OUT/test-$t" ] || continue
    { date +%T; for r in $rows; do CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 300 "$OUT/test-$t" $L $r; e=$?; echo "exit $r $e"
        if [ $e != 0 ]; then CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 "$OUT/test-$t" sanity; echo "sanity exit $?"; fi; done; date +%T; } >> "$OUT/run-$t.txt" 2>&1
  done
fi
