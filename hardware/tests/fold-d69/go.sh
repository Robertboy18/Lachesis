#!/usr/bin/env bash
# HWFOLD1 fold-d69: does an observed completion make a bulk operation's accesses visible to the generic proxy at its
# observer (D69 folded into Graph.exits)? Read README.md first.
# OUT (a new absolute directory) receives, per toolchain, OUT/<ptxas version, e.g. 13.3.73>/fold-d69-<row>.{ptx,cubin,
# sass,audit} and toolchain.txt, then each row's .out. PTXAS_LIST names the offline assemblers in turn (default the CUDA
# 13.3 and 12.9 ptxas under /usr/local); CUDA_HOME (default /usr/local/cuda-13.3) supplies cuobjdump, the headers and the
# driver stub; CUDA_ARCH defaults to sm_103a. Preflight: every row assembled and its SASS checked (audit.py); a row
# whose check is not PASS stops the script before any GPU work. ASSEMBLE_ONLY=1 stops after the preflight. Then the run:
# each toolchain's rows in turn, SECONDS_PER_ROW (60) each, on visible device 0, running the very cubin audited.
# Knobs: SECONDS_PER_ROW, TRIALS (4096 per pair or CTA per launch), LINE (512 bytes), QUEUE (98304 bytes), FLOOD (1),
# ROWS (names; default every row). Exit 1 if a row fails to assemble, its check is not PASS, or it exits nonzero.
: "${CUDA_HOME:=/usr/local/cuda-13.3}"
export CUDA_HOME
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS, check and result of every row}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
secs=${SECONDS_PER_ROW:-60}
trials=${TRIALS:-4096}
line=${LINE:-512}
queue=${QUEUE:-98304}
# name PATTERN OP WAIT WREL RACQ RFENCE BMODE (probe.ptx.in's defines; README.md's table)
rows=(
    "a_main 1 1 1 1 1 1 0"
    "a_red 1 2 1 1 1 1 0"
    "a_nowait 1 1 0 1 1 1 0"
    "a_bare 1 1 1 0 0 0 0"
    "a_cal 1 1 0 0 0 0 0"
    "a_cal_red 1 2 0 0 0 0 0"
    "b_main 2 0 0 0 0 0 1"
    "b_race 2 0 0 0 0 0 2"
    "b_pre 2 0 0 0 0 0 3"
    "b_detect 2 0 0 0 0 0 4"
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
        read -r name pat op wait wrel racq rfence bmode <<< "$row"
        defs=(PATTERN="$pat" OP="$op" WAIT="$wait" WREL="$wrel" RACQ="$racq" RFENCE="$rfence" BMODE="$bmode"
              LINE="$line" QUEUE="$queue" TRIALS="$trials" FLOOD="${FLOOD:-1}")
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
        read -r name pat _ <<< "$row"
        stem=$dir/${here##*/}-$name
        printf '\n== %s %s ==\n' "${dir##*/}" "$name"
        rc=0
        timeout --kill-after=5s "$((secs + 60))s" "$work/harness" "$stem.cubin" "$work/unused.cubin" "$pat" "$secs" \
            "$trials" "$line" "$queue" > "$stem.out" 2>&1 || rc=$?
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
        printf '%s %s %s %s\n' "${dir##*/}" "$name" "$(grep -m1 '^valid=' "$stem.out" || true)" "$(tail -n 1 "$stem.out")"
    done
done
exit "$status"
