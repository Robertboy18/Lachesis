#!/usr/bin/env bash
# HWCTA3 cta2-price: B300 prices of the two-CTA pick's open kernel edits (HW-G1, HW-H5, HW-H9) and (HWCTA4) the relay
# warp's arms, then the Part 2 holder rows (../cta2-pair's d_hsh and d_mmah with the carveout). Read README.md first.
# OUT (a new absolute directory) receives, per toolchain, OUT/<ptxas version, e.g. 13.3.73>/cta2-price-<build>.{ptx,
# cubin,sass,audit} and toolchain.txt; then, per bench (f4k, f8k, g), OUT/<version>/<bench>/{bench.out,timing.csv,
# checks.txt,gpu.csv,summary.md}; the Part 2 rerun goes to OUT/cta2-pair/ by ../cta2-pair/go.sh. PTXAS_LIST names the
# offline assemblers in turn (default the CUDA 13.3 and 12.9 ptxas under /usr/local); CUDA_HOME (default
# /usr/local/cuda-13.3) supplies cuobjdump, the headers and the driver stub; CUDA_ARCH defaults to sm_103a.
# Preflight: every build assembled and its SASS checked against its shape's B (audit.py); a build whose check is not
# PASS stops the script before any GPU work; the Part 2 rows' own preflight follows. ASSEMBLE_ONLY=1 stops after both.
# Then the run, on visible device 0, running the very cubins audited: each toolchain's three benches (ROUNDS, default
# 512, rounds each; a bench still running after KILL seconds, default 200, is killed), then the Part 2 rows
# (SECONDS_PER_ROW, default 30), d_hsh and d_mmah only. PART2=0 skips the Part 2 rows. REGCHECK_PTX, if set, names
# fa4-clc-causal-2cta's captured PTX, which the preflight assembles at the added warp's register limits (regcheck.txt). Exit 1 if a build fails to assemble or its check is
# not PASS, or a bench or row exits nonzero.
: "${CUDA_HOME:=/usr/local/cuda-13.3}"
# CUDA numbers devices as nvidia-smi does, so CUDA_VISIBLE_DEVICES and the GPU sampler name the same B300
: "${CUDA_DEVICE_ORDER:=PCI_BUS_ID}"
export CUDA_HOME CUDA_DEVICE_ORDER
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the PTX, cubin, SASS, check and result of every build and bench}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
rounds=${ROUNDS:-512}
kill=${KILL:-200}
# name, then probe.ptx.in's defines (README.md's arms). B first in each shape: every other build is audited beside it.
builds=(
    "f_B SHAPE=1"
    "f_E SHAPE=1 EREACQ=1"
    "f_G1 SHAPE=1 EREACQ=1 RELAY=1"
    "f_G2 SHAPE=1 EREACQ=1 RELAY=2"
    "f_G3 SHAPE=1 EREACQ=1 RELAY=3"
    "f_EP SHAPE=1 EREACQ=1 EPSPIN=1500"
    "f_H5 SHAPE=1 CLCREL=1"
    "f_RA SHAPE=1 RESPACQ=1"
    "f_ALL SHAPE=1 EREACQ=1 RELAY=1 CLCREL=1 RESPACQ=1"
    "f_EW SHAPE=1 EREACQ=1 RELAY=4 NOFENCE=1"
    "f_G4 SHAPE=1 EREACQ=1 RELAY=4"
    "f_G5 SHAPE=1 RELAY=5"
    "f_G6 SHAPE=1 EREACQ=1 RELAY=6"
    "g_B SHAPE=2"
    "g_E SHAPE=2 EREACQ=1"
    "g_G1 SHAPE=2 EREACQ=1 RELAY=1"
    "g_G2 SHAPE=2 EREACQ=1 RELAY=2"
    "g_G3 SHAPE=2 EREACQ=1 RELAY=3"
    "g_EP SHAPE=2 EREACQ=1 EPSPIN=1500"
    "g_H5 SHAPE=2 CLCREL=1"
    "g_RA SHAPE=2 RESPACQ=1"
    "g_H9 SHAPE=2 RESPACQ=1 MAPA=1 B128=1"
    "g_ALL SHAPE=2 EREACQ=1 RELAY=1 CLCREL=1 RESPACQ=1 MAPA=1 B128=1"
    "g_EW SHAPE=2 EREACQ=1 RELAY=4 NOFENCE=1"
    "g_G4 SHAPE=2 EREACQ=1 RELAY=4"
    "g_G5 SHAPE=2 RELAY=5"
    "g_G6 SHAPE=2 EREACQ=1 RELAY=6"
)
# bench, the builds' prefix
benches=("f4k f" "f8k f" "g g")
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
    for build in "${builds[@]}"; do
        read -r -a parts <<< "$build"
        name=${parts[0]}
        defs=("${parts[@]:1}")
        prepare "$name" "${defs[@]/#/-D}"
        stem=$SASS_DIR/${here##*/}-$name
        if [[ -n $prep_note || ! -s $cubin ]]; then
            echo "sass_check=UNDECIDED no cubin"
            status=1
            continue
        fi
        cp "$cubin" "$stem.cubin"
        "$cuda/bin/cuobjdump" -sass "$cubin" > "$stem.sass"
        base=$SASS_DIR/${here##*/}-${name%%_*}_B.sass
        rc=0
        python3 -I -B "$here/audit.py" "$stem.sass" "$base" "${defs[@]}" > "$stem.audit" || rc=$?
        printf 'sass_check=%s\n' "$(head -n 1 "$stem.audit")"
        if (( rc != 0 )); then status=1; fi
    done
    # the added relay warp's register cost on fa4-clc-causal-2cta itself (REGCHECK_PTX: the captured kernel's PTX, read
    # only): ptxas's register and spill report as captured, then with one more warp (.reqntid 544, .maxnreg 120) and the
    # softmax's setmaxnreg.inc at 184 or 176; only the limits change, the warp's code is not added (informative)
    if [[ -n ${REGCHECK_PTX:-} ]]; then
        for inc in 192 184 176; do
            src=$work/regcheck-$inc.ptx
            if (( inc == 192 )); then
                cp "$REGCHECK_PTX" "$src"
            else
                sed -e 's/^\.reqntid 512, 1, 1$/.reqntid 544, 1, 1/' -e 's/\.maxnreg 128$/.maxnreg 120/' \
                    -e "s/setmaxnreg\.inc\.sync\.aligned\.u32[[:space:]]*192;/setmaxnreg.inc.sync.aligned.u32 $inc;/" \
                    "$REGCHECK_PTX" > "$src"
                if (( $(grep -c -e '^\.reqntid 544, 1, 1$' -e '\.maxnreg 120$' \
                        -e "setmaxnreg\.inc\.sync\.aligned\.u32 $inc;" "$src") != 3 )); then
                    echo "inc=$inc UNDECIDED: the captured kernel's limits are not where this check looks"
                    continue
                fi
            fi
            rc=0
            report=$("$PTXAS" -v -O3 -arch="$arch" "$src" -o "$work/regcheck.cubin" 2>&1) || rc=$?
            { grep -E 'registers|spill|error|warning' <<< "$report" || true; } | sed "s/^/inc=$inc /"
            printf 'inc=%s ptxas_exit=%s\n' "$inc" "$rc"
        done > "$SASS_DIR/regcheck.txt"
        printf 'regcheck (fa4-clc-causal-2cta, softmax registers 192 as captured, 184, 176 with a 17th warp):\n'
        sed 's/^/    /' "$SASS_DIR/regcheck.txt"
    fi
    # H9 against RA: E-mapa and E-b128 beside the .acquire.cluster response waits (predicted: no opcode change in the
    # loops; the prologue's mapa form may change)
    if [[ -s $SASS_DIR/${here##*/}-g_H9.sass && -s $SASS_DIR/${here##*/}-g_RA.sass ]]; then
        python3 -I -B "$here/audit.py" --delta "$SASS_DIR/${here##*/}-g_H9.sass" "$SASS_DIR/${here##*/}-g_RA.sass" \
            > "$SASS_DIR/h9-delta.txt"
        printf 'g_H9 - g_RA opcodes: %s\n' "$(tr '\n' ' ' < "$SASS_DIR/h9-delta.txt")"
    fi
done
if (( status != 0 )); then
    printf '\n== preflight: a build did not assemble or its sass_check is not PASS (see OUT/*/*.audit); no GPU run ==\n'
    exit 1
fi
printf '\n== preflight: every build assembled, every sass_check PASS ==\n'
# the holder rows only (T1448's other six rows stand): with the carveout at 100 on both kernels (../cta2-pair's harness)
part2=(d_hsh d_mmah)
if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then
    if [[ ${PART2:-1} == 1 ]]; then
        ASSEMBLE_ONLY=1 OUT=$OUT/cta2-pair ROWS="${part2[*]}" "$here/../cta2-pair/go.sh" || exit 1
    fi
    exit 0
fi

build_harness "$here/harness.cpp"
smi=$(command -v nvidia-smi || true)
for dir in "${dirs[@]}"; do
    for bench in "${benches[@]}"; do
        read -r shape prefix <<< "$bench"
        run=$dir/$shape
        mkdir -p "$run"
        armv=()
        for build in "${builds[@]}"; do
            read -r name _ <<< "$build"
            if [[ $name == "${prefix}_"* ]]; then armv+=("${name#*_}=$dir/${here##*/}-$name.cubin"); fi
        done
        printf '\n== %s %s ==\n' "${dir##*/}" "$shape"
        sampler=
        if [[ -n $smi ]]; then
            "$smi" ${CUDA_VISIBLE_DEVICES:+-i "${CUDA_VISIBLE_DEVICES%%,*}"} --query-compute-apps=pid,name --format=csv,noheader \
                > "$run/apps.txt" 2>&1 || true
            "$smi" ${CUDA_VISIBLE_DEVICES:+-i "${CUDA_VISIBLE_DEVICES%%,*}"} \
                --query-gpu=timestamp,clocks.sm,power.draw,temperature.gpu,clocks_event_reasons.active \
                --format=csv,noheader -lms 500 > "$run/gpu.csv" 2>&1 &
            sampler=$!
        fi
        rc=0
        timeout --kill-after=5s "${kill}s" "$work/harness" "$shape" "$rounds" "$run/timing.csv" "$run/checks.txt" \
            "${armv[@]}" > "$run/bench.out" 2>&1 || rc=$?
        if [[ -n $sampler ]]; then kill "$sampler" 2> /dev/null || true; wait "$sampler" 2> /dev/null || true; fi
        printf 'bench_exit=%s\n' "$rc" >> "$run/bench.out"
        cat "$run/bench.out" "$run/checks.txt" 2> /dev/null || true
        if (( rc != 0 )); then status=1; fi
        if [[ -s $run/timing.csv ]]; then
            python3 -I -B "$here/price.py" "$run/timing.csv" "$run/checks.txt" "$run/bench.out" "$run/gpu.csv" \
                > "$run/summary.md" || status=1
            cat "$run/summary.md"
        fi
    done
done
if [[ ${PART2:-1} == 1 ]]; then
    printf '\n== Part 2 holder rows (../cta2-pair, rows %s, carveout 100) ==\n' "${part2[*]}"
    OUT=$OUT/cta2-pair ROWS="${part2[*]}" "$here/../cta2-pair/go.sh" || status=1
fi
printf '\n== summary (each toolchain judged by its own rows; never pooled) ==\n'
for dir in "${dirs[@]}"; do
    for bench in "${benches[@]}"; do
        read -r shape _ <<< "$bench"
        printf '%s %s: %s\n' "${dir##*/}" "$shape" "$(tail -n 1 "$dir/$shape/bench.out" 2> /dev/null)"
    done
done
exit "$status"
