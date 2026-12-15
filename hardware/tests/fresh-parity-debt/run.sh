#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness
cases=(zero_debt expected_16 expected_16_arrived early_complete_minus16)
for mode in "${!cases[@]}"; do
    name=${cases[mode]}
    prepare "$name" -DMODE="$mode"
    run_row "$name" "${BLOCKS:-32}" 64 "${LAUNCHES:-16}"
done
exit "$status"
