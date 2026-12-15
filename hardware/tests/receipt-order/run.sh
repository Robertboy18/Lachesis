#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness
cases=(query_commit query_native commit_init commit_ready commit_lost_credit commit_arrive arrive_early
       bulk_init bulk_ready bulk_lost_credit bulk_expect expect_early expect_late query_after_commit arrive_late
       bulk_split_expect split_early commit_plain_arrive plain_early plain_late commit_fresh_init bulk_fresh_init
       pair_arrive_commit pair_commit_arrive lone_arrive lone_arrive_phase1)
modes=(0 13 1 3 4 2 20 6 14 5 18 19 17 22 23 24 25 8 9 7 21 11 12 10 16 15)
if [[ "$arch" == sm_90* ]]; then modes=(24 25 8 9 7 21 11 12 10 16 15); fi
for flood in ${FLOODS:-0 1}; do
    for mode in "${modes[@]}"; do
        name=${cases[mode]}.flood$flood
        prepare "$name" -DMODE="$mode" -DFLOOD="$flood"
        run_row "$name" "${BLOCKS:-48}" 128 "${LAUNCHES:-32}"
    done
done
exit "$status"
