#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
if [[ "$arch" == sm_90* ]]; then echo 'tcgen05 requires Blackwell'; exit 2; fi
build_harness
cases=(relaxed handoff_first fenced_acquire)
for mode in 1 2 0; do
    name=${cases[mode]}
    prepare "$name" -DMODE="$mode" -DHOLD_NS="${HOLD_NS:-60000}"
    run_row "$name" 0 64 "${LAUNCHES:-16}" tmem
done
exit "$status"
