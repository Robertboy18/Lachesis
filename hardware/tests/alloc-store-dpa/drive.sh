#!/usr/bin/env bash
# R5 / alloc_store_dpa driver. Runs on one board-held GPU. Writes per-arm stdout to $OUT.
# REAL = paired-alloc hand-over (mode 0). CAL = no hand-over, spin S (mode 1), swept so some
# spin places the odd load at/after REAL's measured odd-load time, to separate order from delay.
set -u
BIN="${BIN:-./alloc_store_dpa.bin}"
OUT="${OUT:?set OUT}"; mkdir -p "$OUT"
N="${N:-100000}"
TAG="${TAG:-13.3}"
echo "=== toolchain $TAG, $(/usr/local/cuda-13.3/bin/ptxas --version 2>/dev/null | tail -1) ===" | tee "$OUT/run-$TAG.txt"
nvidia-smi --query-gpu=index,name,memory.used,utilization.gpu --format=csv,noheader 2>&1 | tee "$OUT/gpu-$TAG.txt"
echo "--- REAL (paired-alloc hand-over) ---" | tee -a "$OUT/run-$TAG.txt"
timeout 120 "$BIN" 0 0 "$N" 2>&1 | tee -a "$OUT/run-$TAG.txt"; echo "rc=${PIPESTATUS[0]}" | tee -a "$OUT/run-$TAG.txt"
for S in 0 256 512 1024 2048 4096 8192 16384; do
  echo "--- CAL (no hand-over) spin $S ---" | tee -a "$OUT/run-$TAG.txt"
  timeout 120 "$BIN" 1 "$S" "$N" 2>&1 | tee -a "$OUT/run-$TAG.txt"; echo "rc=${PIPESTATUS[0]}" | tee -a "$OUT/run-$TAG.txt"
done
echo "=== done $TAG ===" | tee -a "$OUT/run-$TAG.txt"
