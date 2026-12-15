#!/bin/bash
# TMAP-BOUNDS: what a tile copy touches outside its in-bounds samples (README.md).
# It runs on the first GPU CUDA_VISIBLE_DEVICES names, refusing to run without it or while anything else runs there,
# writes only under OUT (a new directory it creates), and never connects to another machine.
set -euo pipefail

die() {
  echo "TMAP-BOUNDS: $*" >&2
  exit 1
}

[ -n "${CUDA_VISIBLE_DEVICES:-}" ] || die "CUDA_VISIBLE_DEVICES is unset or empty: set it to the GPU this may use"
# CUDA numbers devices in PCI bus order, as nvidia-smi does; nvidia-smi is then addressed by the GPU's bus ID.
export CUDA_DEVICE_ORDER=PCI_BUS_ID
BUS=$(nvidia-smi --query-gpu=pci.bus_id --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES%%,*}") || BUS=
[[ $BUS =~ ^[0-9A-Fa-f]+:[0-9A-Fa-f]+:[0-9A-Fa-f]+\.[0-9A-Fa-f]+$ ]] || die "nvidia-smi gives no bus ID for GPU ${CUDA_VISIBLE_DEVICES%%,*}"
# Why a deliberate fault could reach other work (an MPS control daemon, or a process on this GPU), or nothing. The
# daemon is found by its command line: a process name keeps only 15 characters, so `pgrep -x` cannot match it.
not_alone() {
  local apps
  if pgrep -f '^([^ ]*/)?nvidia-cuda-mps-control( |$)' > /dev/null; then
    echo "an MPS control daemon is running"
  elif ! apps=$(nvidia-smi --query-compute-apps=pid --format=csv,noheader -i "$BUS"); then
    echo "nvidia-smi cannot list its processes"
  elif [ -n "$apps" ]; then
    echo "processes $(paste -sd, - <<< "$apps") run on it"
  fi
}
why=$(not_alone)
[ -z "$why" ] || die "GPU $BUS: $why"
# OUT names a new directory; a relative OUT is taken from the directory go.sh is run from.
[ -n "${OUT:-}" ] || die "set OUT to a new directory for the results"
mkdir "$OUT" || die "OUT must name a new directory with an existing parent: $OUT"
OUT=$(cd "$OUT" && pwd -P)
cd "$(dirname "$0")"
H=$PWD
VERSIONS=${VERSIONS:-12.9 13.0 13.1 13.2 13.3 13.4}
ARCHS=${ARCHS:-sm_100f sm_90a}
MODES=${MODES:-plain sanitizer}
MAPS=${MAPS:-driver replace}
ONLY=${ONLY:-}
B=$OUT/build
L=$OUT/logs

mkdir -p "$B" "$L" "$OUT/tmp"
export TMPDIR=$OUT/tmp CUDA_CACHE_DISABLE=1
exec > >(tee -a "$OUT/go.log") 2>&1

# ptxas and cuobjdump of CUDA version v: $CUDA_ROOT_<v with _ for .> if set, else $CUDA_PREFIX<v> (default /usr/local/cuda-<v>).
cuda_root() {
  local var=CUDA_ROOT_${1//./_}
  echo "${!var:-${CUDA_PREFIX:-/usr/local/cuda-}$1}"
}

found=()
for v in $VERSIONS; do
  if [ -x "$(cuda_root "$v")/bin/ptxas" ]; then found+=("$v"); else echo "ptxas $v not found at $(cuda_root "$v")/bin/ptxas: skipped"; fi
done
[ ${#found[@]} -gt 0 ] || die "no ptxas found"

# The host harness and compute-sanitizer come from one CUDA (default the newest found).
CUDA_HOME=${CUDA_HOME:-$(cuda_root "${found[${#found[@]}-1]}")}
SANITIZER=${SANITIZER:-$CUDA_HOME/bin/compute-sanitizer}
[ -f "$CUDA_HOME/include/cuda.h" ] || die "no cuda.h under $CUDA_HOME"
if [[ " $MODES " == *" sanitizer "* && ! -x $SANITIZER ]]; then die "compute-sanitizer not found at $SANITIZER"; fi

echo "== build"
"${CXX:-g++}" -O2 -std=c++17 -pthread -I"$CUDA_HOME/include" -I"$H/../common" "$H/harness.cpp" \
  -o "$B/harness" -L"$CUDA_HOME/lib64/stubs" -lcuda
for a in $ARCHS; do
  sed "s/^\.target sm_100f\$/.target $a/" "$H/probe.ptx" > "$B/probe-$a.ptx"
  grep -q "^\.target $a\$" "$B/probe-$a.ptx" || die "could not retarget probe.ptx to $a"
done
pids=()
for v in "${found[@]}"; do
  r=$(cuda_root "$v")
  "$r/bin/ptxas" --version | tail -1 || true
  for a in $ARCHS; do
    log=$L/build-$v-$a.txt
    cub=$B/probe-$v-$a.cubin
    ( rc=0; "$r/bin/ptxas" -O3 -arch="$a" "$B/probe-$a.ptx" -o "$cub" > "$log" 2>&1 || rc=$?
      echo "rc=$rc" >> "$log"
      if [ "$rc" = 0 ]; then "$r/bin/cuobjdump" -sass "$cub" > "$L/probe-$v-$a.sass" 2>&1 || true; fi ) &
    pids+=($!)
  done
done
# Wait for these compiles only: a bare `wait` also waits for the `tee` process substitution above, which never exits.
wait "${pids[@]}"

# One row in one process: its `outcome=` line, or why there is none.
outcome() {
  grep -m1 '^outcome=' "$1" || echo "outcome=none(exit $2)"
}
# Before a run: the kernel log's newest timestamp (empty if its lines have none), or `unreadable`.
log_mark() {
  local stamps
  if stamps=$(dmesg 2>/dev/null | sed -n 's/^\[ *\([0-9][0-9]*\.[0-9][0-9]*\)\].*/\1/p'); then
    tail -n 1 <<< "$stamps"
  else
    echo unreadable
  fi
}
# After a run that faulted: the Xid lines (the driver's fault reports) logged after mark $2 for the process of log $1 (its
# `info pid=` line), as ` xid=<Xid>[@<fault address>],...`, ` xid=none`, or ` xid=unreadable`; a line on this GPU whose
# pid the driver did not know gives `unknown-pid(<Xid>)[@<fault address>]`.
xid() {
  local klog
  if [ "$2" = unreadable ] || ! klog=$(dmesg 2>/dev/null); then
    echo " xid=unreadable"
    return
  fi
  python3 -I -B -c '
import re, sys
pid, since, bus = sys.argv[1], sys.argv[2], sys.argv[3].lower()
gpu = ":" + bus.split(":", 1)[-1].rsplit(".", 1)[0]  # 00000000:3B:00.0 -> :3b:00, as an Xid line ends its PCI address
found = []
for line in sys.stdin.buffer.read().decode("utf-8", "replace").splitlines():
    t = re.match(r"\[\s*(\d+\.\d+)\]", line)
    if "Xid" not in line or (t and since and float(t[1]) <= float(since)):
        continue
    code = re.search(r"Xid \(([^)]*)\): (\d+)", line)
    number = code[2] if code else "?"
    if "pid=%s," % pid in line:
        entry = number
    elif re.search(r"pid=\x27?<unknown>", line) and code and code[1].lower().endswith(gpu):
        entry = "unknown-pid(%s)" % number
    else:
        continue
    at = re.search(r"@ (0x[\da-fA-F_]+)", line)
    found.append(entry + ("@" + at[1].replace("_", "") if at else ""))
print(" xid=" + (",".join(dict.fromkeys(found)) or "none"))' "$(sed -n 's/^info pid=//p' "$1")" "$2" "$BUS" <<< "$klog"
}
run_plain() {
  local rc=0 mark o x=
  mark=$(log_mark)
  timeout -k 2 30 "$B/harness" "$1" "$2" "$3" > "$4" 2>&1 || rc=$?
  o=$(outcome "$4" "$rc")
  if [[ $o == *fault:* ]]; then x=$(xid "$4" "$mark"); fi
  echo "$o$x"
}
run_sanitizer() {
  local rc=0 mark o n first x=
  mark=$(log_mark)
  WATCHDOG_S=60 timeout -k 5 300 "$SANITIZER" --tool memcheck "$B/harness" "$1" "$2" "$3" > "$4" 2>&1 || rc=$?
  o=$(outcome "$4" "$rc")
  n=$(grep -m1 -o 'ERROR SUMMARY: [0-9]*' "$4" | grep -o '[0-9]*$' || echo '?')
  first=$(grep -E '^========= +[A-Z]' "$4" | grep -v -e 'COMPUTE-SANITIZER' -e 'ERROR SUMMARY' | sed -n '1s/^========= *//p' | cut -c1-120 || true)
  if [[ $o == *fault:* ]]; then x=$(xid "$4" "$mark"); fi
  echo "$o errors=$n$x${first:+ first=\"$first\"}"
}

# After a run that did not complete: does this build's copy-free launch still complete? If not, stop.
healthy() {
  [ "$(run_plain "$1" none driver "$2")" = "outcome=complete check=ok" ]
}

echo "== run on CUDA_VISIBLE_DEVICES=$CUDA_VISIBLE_DEVICES${ONLY:+, rows starting with: $ONLY}"
# Every row the harness lists or, with ONLY (space-separated prefixes), each whose name starts with one of them.
ROWS=()
while read -r entry; do
  if [ -z "$ONLY" ]; then ROWS+=("$entry"); continue; fi
  for p in $ONLY; do
    if [[ ${entry%% *} == "$p"* ]]; then ROWS+=("$entry"); break; fi
  done
done < <("$B/harness" --list)
[ ${#ROWS[@]} -gt 0 ] || die "the harness listed no rows${ONLY:+ starting with: $ONLY}"
RESULTS=$OUT/results.txt
: > "$RESULTS"
for v in "${found[@]}"; do
  for a in $ARCHS; do
    tag="ptxas=$v arch=$a"
    cub=$B/probe-$v-$a.cubin
    if [ ! -s "$cub" ]; then
      echo "build $tag: not built ($(tail -1 "$L/build-$v-$a.txt"))" | tee -a "$RESULTS"
      continue
    fi
    d=$L/$v-$a
    mkdir -p "$d"
    # Each build's deliberate faults begin only while the GPU is still ours alone.
    why=$(not_alone)
    if [ -n "$why" ]; then
      echo "stopped: before $tag, GPU $BUS: $why" | tee -a "$RESULTS"
      break 2
    fi
    # A build for another architecture does not load on this device.
    first=$(run_plain "$cub" none driver "$d/none.txt")
    if [ "$first" != "outcome=complete check=ok" ]; then
      echo "build $tag: not run: $first" | tee -a "$RESULTS"
      continue
    fi
    echo "$(grep -m1 '^device=' "$d/none.txt" || true) pci_bus_id=$BUS"
    for entry in "${ROWS[@]}"; do
      read -r row role ctl cal <<< "$entry"
      for m in $MAPS; do
        line="$row role=$role${ctl:+ ctl=$ctl}${cal:+ cal=$cal} map=$m $tag"
        sick=
        for mode in $MODES; do
          log=$d/$row.$m.$mode.txt
          if [ "$mode" = plain ]; then o=$(run_plain "$cub" "$row" "$m" "$log"); else o=$(run_sanitizer "$cub" "$row" "$m" "$log"); fi
          line+=" | $mode: $o"
          if [[ $o != outcome=complete* ]] && ! healthy "$cub" "$log.health"; then sick=$mode; break; fi
        done
        echo "$line" | tee -a "$RESULTS"
        if [ -n "$sick" ]; then
          echo "stopped: a copy-free launch failed after $row ($m, $sick); later rows would not be valid" | tee -a "$RESULTS"
          break 4
        fi
      done
    done
  done
done

echo "== summary"
# Per row and map kind, each distinct outcome with the builds giving it. A question row's fault is `counted` only if, in
# the same build, map kind and mode, its control completed with check=ok and, when it names one, its calibration faulted
# with the same CUDA error; else `uncounted(control <its outcome>, cal <its outcome>)`, naming each that failed.
python3 -I -B - "$RESULTS" > "$OUT/summary.md" <<'PY'
import collections, re, sys
runs = collections.OrderedDict()  # (row, role, ctl, cal, map kind) -> build -> mode -> outcome
for line in open(sys.argv[1]):
    head, *parts = [p.strip() for p in line.rstrip('\n').split(' | ')]
    m = re.match(r'(\S+) role=(\S+)(?: ctl=(\S+))?(?: cal=(\S+))? map=(\S+) ptxas=(\S+) arch=(\S+)$', head)
    if not m:
        continue
    modes = runs.setdefault(m.group(1, 2, 3, 4, 5), collections.OrderedDict()).setdefault(f'{m[6]}/{m[7]}', {})
    for p in parts:
        mode, outcome = p.split(': ', 1)
        modes[mode] = re.sub(r' (xid=\S+|first=".*")', '', outcome)
by_row = {(row, kind): builds for (row, role, ctl, cal, kind), builds in runs.items()}

def fault(outcome):
    m = re.match(r'outcome=fault:(\S+)', outcome or '')
    return m and m[1]

def state(outcome):  # an outcome's kind, and a completion's check verdict
    m = re.match(r'outcome=([\w:.-]*)( check=[^\s,]*)?', outcome) if outcome else None
    return m[1] + (m[2] or '') if m else 'missing'

print('# TMAP-BOUNDS summary\n')
for (row, role, ctl, cal, kind), builds in runs.items():
    outs = collections.OrderedDict()
    for build, modes in builds.items():
        for mode, outcome in modes.items():
            error = fault(outcome)
            if role == 'q' and error:
                control, calibration = (by_row.get((r, kind), {}).get(build, {}).get(mode) for r in (ctl, cal))
                why = []
                if not re.match(r'outcome=complete check=ok(?=[\s,]|$)', control or ''):
                    why.append('control ' + state(control))
                if cal and fault(calibration) != error:
                    why.append('cal ' + state(calibration))
                outcome += ' uncounted(%s)' % ', '.join(why) if why else ' counted'
            outs.setdefault(f'{mode}: {outcome}', []).append(build)
    print(f'- {row} ({role}, {kind}): ' + '; '.join(f'{o} [{", ".join(b)}]' for o, b in outs.items()))
PY
cat "$OUT/summary.md"
grep -h -e '^build ' -e '^stopped:' "$RESULTS" || true

echo "== hash inputs and outputs"
(cd "$H" && sha256sum probe.ptx harness.cpp go.sh ../common/driver.hpp > "$OUT/sha256.txt")
(cd "$OUT" && sha256sum build/*.ptx build/*.cubin results.txt summary.md >> sha256.txt) || echo "some outputs missing from sha256.txt"
echo "== done $(date); results.txt, summary.md, logs and cubins are in $OUT"
