#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness
effects=(store bulk tensor)
for effect in ${EFFECTS:-0 1 2}; do
    set --
    if (( effect == 2 )); then set -- tensor; fi
    for early in 1 0; do
        name=${effects[effect]}.early$early
        prepare "$name" -DEFFECT="$effect" -DEARLY="$early" -DWINDOW="${WINDOW:-12000}"
        run_row "$name" "${BLOCKS:-48}" 64 "${LAUNCHES:-32}" "$@"
    done
done
exit "$status"
