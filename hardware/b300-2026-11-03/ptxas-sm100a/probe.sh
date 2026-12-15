#!/bin/bash
# Compile-only probes: the same sources for sm_100a, sm_103a and sm_90a with CUDA 13.3, dumping SASS.
N=/usr/local/cuda-13.3/bin
c() { # arch dir src out extra...
  local a=$1 d=$2 s=$3 o=$4; shift 4
  mkdir -p out/$a/$d
  if $N/nvcc -cubin -O3 -std=c++17 -gencode arch=compute_$a,code=sm_$a "$@" -o out/$a/$d/$o.cubin $d/$s > out/$a/$d/$o.build.txt 2>&1; then
    $N/cuobjdump -sass out/$a/$d/$o.cubin > out/$a/$d/$o.sass; rm -f out/$a/$d/$o.cubin; echo "ok $a $d/$o"
  else echo "FAIL $a $d/$o: $(grep -m1 -i error out/$a/$d/$o.build.txt)"; fi
}
$N/nvcc --version | tail -2
for a in 100a 103a 90a; do
  for t in T122 T124 T063 T079 T125 T080 T101; do c $a $t test.cu test; done
  for v in 0 1 2 3; do c $a T089 test.cu test-$v -DONLY=$v; done
  for v in 0 1 2 3 4 5 6 7; do c $a T111 test.cu t$v -DONLY=$v; done
  for v in 8 9; do c $a T111 test-b.cu t$v -DONLY=$v; done
done
for a in 100a 103a; do c $a T055 test.cu test; c $a T055 test-b.cu test-b; done
tar czf probes-out.tgz out
