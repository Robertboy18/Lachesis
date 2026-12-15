#!/bin/bash
# Build tmem-release for sm_103a with each ptxas (nvcc 12.9, 13.0-13.3) and for the driver's JIT (compute_103a PTX
# from nvcc 13.3), dump and audit the SASS; also sm_100a with 13.3 and 12.9, audited only (it does not run on a
# B300). Builds jitdump, which the run uses to take the JIT's cubin. Usage: build.sh OUT (a new absolute directory)
# build.sh OUT consumer: the same for consumer.cu (T1522), as c-<build>, audited by caudit.py.
set -u
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?OUT}
mkdir -p "$out"
cd "$here"
cuda() { echo /usr/local/cuda-$1/bin; }
if [ "${2:-}" = consumer ]; then
  for v in 12.9 13.0 13.1 13.2 13.3; do
    (
      "$(cuda $v)/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -Xptxas -v consumer.cu -o "$out/c-$v" \
        > "$out/cbuild-$v.log" 2>&1
      echo "== consumer $v: nvcc $v -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a exit=$?" > "$out/cbuild-$v.txt"
      "$(cuda $v)/nvcc" --version | tail -2 >> "$out/cbuild-$v.txt"
      "$(cuda 13.3)/cuobjdump" -sass "$out/c-$v" > "$out/c-$v.sass"
      python3 caudit.py "$out/c-$v.sass" "$v" > "$out/caudit-$v.tsv"
    ) &
  done
  for v in 12.9 13.3; do
    (
      "$(cuda $v)/nvcc" -O3 -std=c++17 -gencode arch=compute_100a,code=sm_100a -cubin consumer.cu -o "$out/c-$v-100a.cubin" \
        > "$out/cbuild-$v-100a.log" 2>&1
      echo "== consumer $v sm_100a (audit only): nvcc $v -O3 -std=c++17 -gencode arch=compute_100a,code=sm_100a -cubin exit=$?" \
        > "$out/cbuild-$v-100a.txt"
      "$(cuda 13.3)/cuobjdump" -sass "$out/c-$v-100a.cubin" > "$out/c-$v-100a.sass"
      python3 caudit.py "$out/c-$v-100a.sass" "$v-100a" > "$out/caudit-$v-100a.tsv"
    ) &
  done
  (
    "$(cuda 13.3)/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=compute_103a consumer.cu -o "$out/c-jit" \
      > "$out/cbuild-jit.log" 2>&1
    echo "== consumer jit: nvcc 13.3 -O3 -std=c++17 -gencode arch=compute_103a,code=compute_103a exit=$? (the driver JITs the embedded PTX)" > "$out/cbuild-jit.txt"
    "$(cuda 13.3)/nvcc" -O3 -std=c++17 -arch=compute_103a -ptx consumer.cu -o "$out/c-jit.ptx" >> "$out/cbuild-jit.log" 2>&1
    "$(cuda 13.3)/nvcc" --version | tail -2 >> "$out/cbuild-jit.txt"
    [ -x "$out/jitdump" ] || "$(cuda 13.3)/nvcc" -O2 jitdump.cpp -o "$out/jitdump" -lcuda >> "$out/cbuild-jit.log" 2>&1
  ) &
  wait
  cat "$out"/cbuild-{12.9,13.0,13.1,13.2,13.3,jit,12.9-100a,13.3-100a}.txt > "$out/cbuild.txt"
  python3 caudit.py --summary "$out"/caudit-{12.9,13.0,13.1,13.2,13.3}.tsv > "$out/caudit-summary.tsv"
  python3 caudit.py --summary "$out"/caudit-{12.9,13.3}-100a.tsv > "$out/caudit-summary-100a.tsv"
  cat "$out/cbuild.txt"
  exit 0
fi
for v in 12.9 13.0 13.1 13.2 13.3; do
  (
    "$(cuda $v)/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -Xptxas -v test.cu -o "$out/test-$v" \
      > "$out/build-$v.log" 2>&1
    echo "== test $v: nvcc $v -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a exit=$?" > "$out/build-$v.txt"
    "$(cuda $v)/nvcc" --version | tail -2 >> "$out/build-$v.txt"
    "$(cuda 13.3)/cuobjdump" -sass "$out/test-$v" > "$out/test-$v.sass"
    python3 audit.py "$out/test-$v.sass" "$v" > "$out/audit-$v.tsv"
  ) &
done
for v in 12.9 13.3; do
  (
    "$(cuda $v)/nvcc" -O3 -std=c++17 -gencode arch=compute_100a,code=sm_100a -cubin test.cu -o "$out/test-$v-100a.cubin" \
      > "$out/build-$v-100a.log" 2>&1
    echo "== test $v sm_100a (audit only): nvcc $v -O3 -std=c++17 -gencode arch=compute_100a,code=sm_100a -cubin exit=$?" \
      > "$out/build-$v-100a.txt"
    "$(cuda 13.3)/cuobjdump" -sass "$out/test-$v-100a.cubin" > "$out/test-$v-100a.sass"
    python3 audit.py "$out/test-$v-100a.sass" "$v-100a" > "$out/audit-$v-100a.tsv"
  ) &
done
(
  "$(cuda 13.3)/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=compute_103a test.cu -o "$out/test-jit" \
    > "$out/build-jit.log" 2>&1
  echo "== test jit: nvcc 13.3 -O3 -std=c++17 -gencode arch=compute_103a,code=compute_103a exit=$? (the driver JITs the embedded PTX)" > "$out/build-jit.txt"
  "$(cuda 13.3)/nvcc" -O3 -std=c++17 -arch=compute_103a -ptx test.cu -o "$out/test-jit.ptx" >> "$out/build-jit.log" 2>&1
  "$(cuda 13.3)/nvcc" --version | tail -2 >> "$out/build-jit.txt"
  "$(cuda 13.3)/nvcc" -O2 jitdump.cpp -o "$out/jitdump" -lcuda >> "$out/build-jit.log" 2>&1
) &
wait
cat "$out"/build-{12.9,13.0,13.1,13.2,13.3,jit,12.9-100a,13.3-100a}.txt > "$out/build.txt"
python3 summarize_audit.py "$out"/audit-{12.9,13.0,13.1,13.2,13.3}.tsv > "$out/audit-summary.tsv"
python3 summarize_audit.py "$out"/audit-{13.3,12.9}-100a.tsv > "$out/audit-summary-100a.tsv"
for v in 12.9 13.0 13.1 13.2 13.3; do python3 audit.py "$out/test-$v.sass" "$v" --c1; done > "$out/audit-c1.tsv"
cat "$out/build.txt"
