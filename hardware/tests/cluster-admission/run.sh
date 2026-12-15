#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness "$here/harness.cpp"
for size in ${SIZES:-2 4 3 6}; do
    name=cluster$size
    prepare "$name"
    run_row "$name" "$size" "${REPS:-4}" "${BUDGET_NS:-2000000}"
done
exit "$status"
