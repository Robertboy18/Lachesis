#!/bin/bash
cd "$(dirname "$0")"
for v in 12.9 13.0 13.1 13.2 13.3; do
  for a in sm_100a sm_103a; do
    o=census-$v-$a
    nice -n 19 /usr/local/cuda-$v/bin/ptxas -arch=$a census.cu.ptx -o $o.cubin 2> $o.err || { echo "$v $a FAIL $(head -c 300 $o.err)"; continue; }
    nice -n 19 /usr/local/cuda-$v/bin/cuobjdump -sass $o.cubin > $o.sass
    echo "$v $a ok"
  done
done
