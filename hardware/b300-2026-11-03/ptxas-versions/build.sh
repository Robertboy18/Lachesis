# Run on <b300-node> from a folder holding probe.cu: compiles each row with each toolkit, then dumps SASS with 13.3's cuobjdump.
for v in 12.6 12.8 12.9 13.0 13.1 13.2 13.3; do
  archs=90a; case $v in 12.9|13.*) archs="90a 103a";; esac
  for a in $archs; do
    for r in 0 1 2 3 4 5 6 7 8 9 10 11; do
      o=p-$v-$a-$r
      /usr/local/cuda-$v/bin/nvcc -O3 -std=c++17 -gencode arch=compute_$a,code=sm_$a -cubin -DROW=$r -o $o.cubin probe.cu > $o.log 2>&1 \
        && /usr/local/cuda-13.3/bin/cuobjdump -sass $o.cubin > $o.sass 2>&1 || echo "FAIL $o"
    done
  done
done
