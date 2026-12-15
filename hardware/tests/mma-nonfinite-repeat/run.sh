#!/usr/bin/env bash
source "$(dirname "$0")/../common/run.inc"

if [[ ${DRY_RUN:-0} == 1 ]]; then
    "${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror -DCPU_ONLY "$here/harness.cpp" -o "$work/harness"
    for fixture in stable open process wrong; do
        rc=0
        "$work/harness" --dry-run "$fixture" "$work/$fixture.tsv" 4 1 4 2 > "$work/$fixture.log" || rc=$?
        if [[ $fixture == wrong ]]; then [[ $rc == 3 ]]; else [[ $rc == 0 ]]; fi
    done
    "$work/harness" --dry-run stable "$work/baseline.tsv" 4 0 4 2 > "$work/baseline.log"
    for entry in 'stable SUPPORTS one word' 'open REFUTES multiple words within a launch' \
                 'process REFUTES multiple words across launches or processes' 'wrong INVALID controls failed'; do
        read -r fixture verdict <<< "$entry"
        rc=0
        python3 -I -B "$here/report.py" "$work/combined.tsv" "$work/baseline.tsv" "$work/$fixture.tsv" \
            > "$work/summary" || rc=$?
        if [[ $fixture == wrong ]]; then [[ $rc == 1 ]]; else [[ $rc == 0 ]]; fi
        grep -F "result=$verdict" "$work/summary"
    done
    exit
fi

: "${OUT:?Set OUT to a new absolute directory for the results and binaries}"
[[ $OUT == /* && ! -e $OUT ]] || { echo 'OUT must be absolute and unused' >&2; exit 2; }
[[ $arch == sm_103a ]] || { echo 'Use sm_103a for the B300 probe' >&2; exit 2; }
mkdir -p "$OUT"
SASS_DIR=$OUT build_harness "$here/harness.cpp"

tools=${PTXAS_LIST:-"/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas jit"}
launches=${LAUNCHES:-1024}
processes=${PROCESSES:-2}
blocks=${CTAS:-8}
passes=${PASSES:-2}
[[ $processes =~ ^[0-9]+$ ]] && (( processes >= 2 && processes <= 1000 )) || exit 2
exit_status=0

audit() {
    local binary=$1 prefix=$2
    "$cuda/bin/cuobjdump" -sass "$binary" > "$prefix.sass" &&
        python3 -I -B "$here/audit.py" "$prefix.sass" > "$prefix.audit" 2>&1 ||
        { cat "$prefix.audit" 2>/dev/null || true; return 1; }
    tail -n 1 "$prefix.audit"
}

for tool in $tools; do
    if [[ $tool == jit ]]; then
        if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then continue; fi
        unset PTXAS
        tag=jit
    else
        PTXAS=$tool
        tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p') || tag=
        if [[ -z $tag ]]; then echo "toolchain unavailable: $tool" >&2; exit_status=1; continue; fi
    fi
    SASS_DIR=$OUT/$tag
    mkdir "$SASS_DIR"
    status=0
    prepare probe > "$SASS_DIR/compiler.log" 2>&1
    if [[ -n $prep_note ]]; then
        cat "$SASS_DIR/compiler.log"
        if [[ $tag == 12.9.* ]] && grep -Eiq 'unsupported.*(target|[Pp][Tt][Xx] version)|[Pp][Tt][Xx] version.*unsupported|sm_103a.*not defined|\.version[[:space:]]+8\.8.*(does not support|unsupported)' "$SASS_DIR/compiler.log"; then
            echo 'result=SKIPPED ptxas 12.9 rejected the PTX version or target' | tee "$SASS_DIR/summary.txt"
        else
            exit_status=1
        fi
        continue
    fi
    if [[ $tag != jit ]]; then
        cp "$cubin" "$SASS_DIR/probe.cubin"
        input="$SASS_DIR/probe.cubin"
        if ! audit "$input" "$SASS_DIR/probe"; then exit_status=1; continue; fi
    fi
    if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then continue; fi

    reports=()
    failed=0
    merge_flags=()
    for ((p = 0; p < processes; ++p)); do
        prefix="$SASS_DIR/process-$p"
        rc=0
        timeout --kill-after=2s "${PROCESS_TIMEOUT:-180s}" "$work/harness" \
            "$input" "$prefix.cubin" "$prefix.tsv" "$launches" "$p" "$blocks" "$passes" \
            > "$prefix.log" 2>&1 || rc=$?
        printf 'process_exit=%d\n' "$rc" >> "$prefix.log"
        cat "$prefix.log"
        case $rc in
            0) ;;
            3) merge_flags=(--failed-controls) ;;
            124|137)
                echo 'result=INVALID watchdog or process timeout' | tee "$SASS_DIR/summary.txt"
                exit 1 ;;
            *) failed=1; break ;;
        esac
        if [[ $tag == jit ]] && ! audit "$prefix.cubin" "$prefix"; then failed=1; break; fi
        reports+=("$prefix.tsv")
    done
    if (( failed )); then
        echo 'result=INVALID process or SASS audit failed' | tee "$SASS_DIR/summary.txt"
        exit_status=1
    elif ! python3 -I -B "$here/report.py" ${merge_flags[@]+"${merge_flags[@]}"} \
            "$SASS_DIR/elements.tsv" "${reports[@]}" | tee "$SASS_DIR/summary.txt"; then
        exit_status=1
    fi
done
exit "$exit_status"
