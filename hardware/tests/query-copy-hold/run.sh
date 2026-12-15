#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"
build_harness "$here/harness.cpp"
trials=512
# name site query trigger action threads
rows=("q2_read_relaxed 1 0 0 1 256" "q2_first_relaxed 1 5 0 1 256" "q2_noread_relaxed 1 0 0 0 256"
      "q1x_bare_relaxed 1 0 0 3 256" "q1x_store_relaxed 1 0 0 2 256" "q2_read_acq_cta 1 1 0 1 256"
      "q2_read_acq_cluster 1 2 0 1 256" "q2_read_acq_cluster_lane 1 3 0 1 256" "q2_noread_acq_cluster 1 2 0 0 256"
      "q1x_store_acq_cluster 1 2 0 2 256" "q1x_store_acq_cluster_lane 1 3 0 2 256" "q1_relay_relaxed 0 0 0 2 512"
      "q1_relay_first 0 5 0 2 512" "q1_relay_acq_cta 0 1 0 2 512" "q1_timed_relaxed 0 0 1 2 512"
      "q1_timed_acq_cta 0 1 1 2 512" "q1_timed_gated 0 4 1 2 512" "q1_timed_bare_gated 0 4 1 3 512"
      "q1_timed_bare_acq_cta 0 1 1 3 512")
for flood in ${FLOODS:-1}; do
    for row in "${rows[@]}"; do
        read -r name site query trigger action threads <<< "$row"
        if [[ -n ${ROWS:-} && " $ROWS " != *" $name "* ]]; then continue; fi
        prepare "$name.flood$flood" -DSITE="$site" -DQUERY="$query" -DTRIGGER="$trigger" -DACTION="$action" \
            -DFLOOD="$flood" -DTRIALS="$trials" -DDST_BYTES="$((trials * 16))"
        run_row "$name.flood$flood" "$threads" "${LAUNCHES:-64}" "$trials" "$site" "$trigger"
    done
done
exit "$status"
