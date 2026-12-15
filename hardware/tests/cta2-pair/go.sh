#!/usr/bin/env bash
# HWCTA2 cta2-pair: B300 rows for the CTA pair's open forms (paired MMA hand-offs, the paired dealloc handshake, the
# multicast commit before a refill). Read README.md first.
# OUT (a new absolute directory) receives, per toolchain, OUT/<ptxas version, e.g. 13.3.73>/cta2-pair-<row>.{ptx,cubin,
# sass,audit} and toolchain.txt, then each row's .out. PTXAS_LIST names the offline assemblers in turn (default the CUDA
# 13.3 and 12.9 ptxas under /usr/local); CUDA_HOME (default /usr/local/cuda-13.3) supplies cuobjdump, the headers and the
# driver stub; CUDA_ARCH defaults to sm_103a. Preflight: every row assembled and its SASS checked (audit.py); a row
# whose check is not PASS stops the script before any GPU work. ASSEMBLE_ONLY=1 stops after the preflight. Then the run:
# each toolchain's rows in turn, SECONDS_PER_ROW (30) each, on visible device 0, running the very cubin audited; a row
# still running 10 s past its time (the harness's 4 s launch watchdog should end it first) is killed.
# Knobs: SECONDS_PER_ROW, ROUNDS (1024 per launch, PART 1), TRIALS (1024 per launch, PART 3), ITERS (64) and ITERS0 (1)
# (PART 2), SPIN (8192), CHAIN (32), ROWS (names; default every row). The summary prints every `total` line of each row
# (both ranks in Parts 1 and 3; the holder line in Part 2's holder rows). Exit 1 if a row fails to assemble, its check is
# not PASS, or it exits nonzero.
: "${CUDA_HOME:=/usr/local/cuda-13.3}"
export CUDA_HOME
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS, check and result of every row}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
secs=${SECONDS_PER_ROW:-30}
rounds=${ROUNDS:-1024}
trials=${TRIALS:-1024}
knobs=(ITERS="${ITERS:-64}" ITERS0="${ITERS0:-1}" SPIN="${SPIN:-8192}" CHAIN="${CHAIN:-32}")
# name, then probe.ptx.in's defines (README.md's tables). Each calibration follows its questions; the dealloc
# calibrations, which may fault their launch, run last.
rows=(
    "m_geom PART=1 ARRSEM=1 WFENCE=1 LACQ=1 LFENCE=1 EARLY=0"
    "m_fa4 PART=1 ARRSEM=0 WFENCE=0 LACQ=0 LFENCE=0 EARLY=0"
    "m_fence PART=1 ARRSEM=0 WFENCE=0 LACQ=0 LFENCE=1 EARLY=0"
    "m_cal_a PART=1 ARRSEM=0 WFENCE=0 LACQ=0 LFENCE=0 EARLY=1"
    "m_cal_d PART=1 ARRSEM=0 WFENCE=0 LACQ=0 LFENCE=0 EARLY=2"
    "m_nowait PART=1 ARRSEM=0 WFENCE=0 LACQ=0 LFENCE=0 EARLY=3"
    "c_geom PART=3 REFILL=0"
    "c_fa4 PART=3 REFILL=1"
    "c_relaxed PART=3 REFILL=3"
    "c_cal PART=3 REFILL=2"
    "d_bar PART=2 TEAR=2 EARLYRANK=0"
    "d_hs PART=2 TEAR=1 EARLYRANK=0"
    "d_early0 PART=2 TEAR=3 EARLYRANK=0"
    "d_early1 PART=2 TEAR=3 EARLYRANK=1"
    "d_mma PART=2 TEAR=5 EARLYRANK=1"
    "d_hsh PART=2 TEAR=6 EARLYRANK=1 HOLDER=1"
    "d_mmah PART=2 TEAR=5 EARLYRANK=1 HOLDER=1"
    "d_cal PART=2 TEAR=4 EARLYRANK=0"
)
selected=()
names=" "
for row in "${rows[@]}"; do
    read -r name _ <<< "$row"
    names+="$name "
    if [[ -z ${ROWS:-} || " $ROWS " == *" $name "* ]]; then selected+=("$row"); fi
done
for name in ${ROWS:-}; do
    if [[ $names != *" $name "* ]]; then
        echo "ROWS names $name, which is no row (rows:$names)" >&2
        exit 2
    fi
done
if (( ${#selected[@]} == 0 )); then
    echo "no row selected" >&2
    exit 2
fi
mkdir -p "$OUT"
dirs=()
for tool in ${PTXAS_LIST:-/usr/local/cuda-13.3/bin/ptxas /usr/local/cuda-12.9/bin/ptxas}; do
    PTXAS=$tool
    tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    SASS_DIR=$OUT/${tag:?cannot read the release of $tool}
    if [[ -e $SASS_DIR ]]; then
        echo "two toolchains share the tag $tag" >&2
        exit 2
    fi
    mkdir -p "$SASS_DIR"
    { "$PTXAS" --version; "$cuda/bin/cuobjdump" --version; } > "$SASS_DIR/toolchain.txt"
    dirs+=("$SASS_DIR")
    for row in "${selected[@]}"; do
        read -r -a parts <<< "$row"
        name=${parts[0]}
        defs=("${parts[@]:1}" "${knobs[@]}")
        prepare "$name" "${defs[@]/#/-D}"
        stem=$SASS_DIR/${here##*/}-$name
        if [[ -n $prep_note || ! -s $cubin ]]; then
            echo "sass_check=UNDECIDED no cubin"
            status=1
            continue
        fi
        cp "$cubin" "$stem.cubin"
        "$cuda/bin/cuobjdump" -sass "$cubin" > "$stem.sass"
        rc=0
        python3 -I -B "$here/audit.py" "$stem.sass" "${defs[@]}" > "$stem.audit" || rc=$?
        head -n 1 "$stem.audit"
        if (( rc != 0 )); then status=1; fi
    done
    # m_fa4 and m_fence differ only by the leader's after-fence: say whether they compiled to one opcode sequence, or
    # differ only by NOPs and order (the first preflight: one NOP, waiting on no scoreboard, before each MMA run).
    if [[ -s $SASS_DIR/${here##*/}-m_fa4.sass && -s $SASS_DIR/${here##*/}-m_fence.sass ]]; then
        python3 -I -B "$here/audit.py" --ops "$SASS_DIR/${here##*/}-m_fa4.sass" > "$work/fa4.ops"
        python3 -I -B "$here/audit.py" --ops "$SASS_DIR/${here##*/}-m_fence.sass" > "$work/fence.ops"
        if cmp -s "$work/fa4.ops" "$work/fence.ops"; then
            echo "m_fa4/m_fence opcodes: same"
        elif cmp -s <(grep -vx NOP "$work/fa4.ops" | sort) <(grep -vx NOP "$work/fence.ops" | sort); then
            echo "m_fa4/m_fence opcodes: same but for NOPs ($(grep -cx NOP "$work/fa4.ops") and" \
                 "$(grep -cx NOP "$work/fence.ops")) and order"
        else
            echo "m_fa4/m_fence opcodes: differ"
        fi
    fi
done
if (( status != 0 )); then
    printf '\n== preflight: a row did not assemble or its sass_check is not PASS (see OUT/*/*.audit); no GPU run ==\n'
    exit 1
fi
printf '\n== preflight: every row assembled, every sass_check PASS ==\n'
if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then exit 0; fi

build_harness "$here/harness.cpp"
for dir in "${dirs[@]}"; do
    for row in "${selected[@]}"; do
        read -r name part _ <<< "$row"
        part=${part#PART=}
        stem=$dir/${here##*/}-$name
        case $part in 1) n=$rounds ;; 3) n=$trials ;; *) n=0 ;; esac
        if [[ " $row " == *" HOLDER=1 "* ]]; then n=1; fi
        printf '\n== %s %s ==\n' "${dir##*/}" "$name"
        rc=0
        timeout --kill-after=5s "$((secs + 10))s" "$work/harness" "$stem.cubin" "$work/unused.cubin" "$part" "$secs" \
            "$n" > "$stem.out" 2>&1 || rc=$?
        printf 'row_exit=%s\n' "$rc" >> "$stem.out"
        cat "$stem.out"
        if (( rc != 0 )); then status=1; fi
    done
done
printf '\n== summary (each toolchain judged by its own rows; never pooled) ==\n'
for dir in "${dirs[@]}"; do
    for row in "${selected[@]}"; do
        read -r name _ <<< "$row"
        stem=$dir/${here##*/}-$name
        printf '%s %s %s\n' "${dir##*/}" "$name" "$(tail -n 1 "$stem.out")"
        { grep '^total' "$stem.out" || true; } | sed 's/^/    /'
    done
done
exit "$status"
