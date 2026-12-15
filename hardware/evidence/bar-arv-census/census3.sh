#!/bin/bash
cd "$(dirname "$0")"
for v in 12.9 13.0 13.1 13.2 13.3; do
  o=census3-$v; nice -n 19 /usr/local/cuda-$v/bin/ptxas -arch=sm_100a census3.ptx -o $o.cubin 2> $o.err || { echo "$v FAIL $(head -c 300 $o.err)"; continue; }
  nice -n 19 /usr/local/cuda-$v/bin/cuobjdump -sass $o.cubin > $o.sass; echo "$v ok"
done
