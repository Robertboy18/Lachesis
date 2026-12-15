#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness
masks=(0xffffffff 0x00000003 0x80000003 0x80000001)
peers=(1 1 1 31)
for index in "${!masks[@]}"; do
    for drop in 0 1; do
        name=mask${masks[index]}.exit$drop
        prepare "$name" -DMASK="${masks[index]}" -DPEER="${peers[index]}" -DDROP="$drop"
        run_row "$name" 1 32 "${LAUNCHES:-8}" mapped
    done
done
exit "$status"
