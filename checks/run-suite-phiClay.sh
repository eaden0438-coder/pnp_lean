#!/bin/bash
# Independent checker suite for lib PCNPStep2 (Milestone B: φ_Clay / toSet).
# Local only; no push.
# Non-fresh leanchecker --verbose is attempted last: OOM is a known limit.
set -u
cd /workspace/artifacts/pnp_lean
MASTER=checks/suite-20261202-phiClay.log
: > "$MASTER"
stamp() { date '+%Y-%m-%d %H:%M:%S Asia/Shanghai'; }
log() { echo "$*" | tee -a "$MASTER"; }

append_time() {
  local tfile="$1"
  {
    echo "--- /usr/bin/time ---"
    if [[ -f "$tfile" ]]; then
      grep -E 'Maximum resident|User time|System time|Elapsed \(wall|Exit status|Command being' "$tfile" || true
    else
      echo "(no time file)"
    fi
  } >> "$MASTER"
}

run_logged() {
  local name="$1"; shift
  local out="checks/${name}.out"
  local tfile="checks/time-${name}.txt"
  log "=== $name start $(stamp) ==="
  python3 checks/run_timed.py -o "$tfile" "$@" > "$out" 2>&1
  local ex=$?
  log "END $name $(stamp) exit $ex"
  echo "--- output (trimmed) ---" >> "$MASTER"
  grep -v 'warning:.*imports `' "$out" | tail -40 >> "$MASTER" || tail -20 "$out" >> "$MASTER"
  append_time "$tfile"
  return $ex
}

log "SUITE START $(stamp)"
log "Target: PCNPStep2 (Milestone B: ToSet, OmegaArith, UniverseIso, PhiClay)"
log "HEAD: $(git rev-parse HEAD)"

run_logged leanchecker-fresh-PhiClay lake env leanchecker --fresh --verbose PCNPStep2 || true

log "=== leanexport-PhiClay start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PhiClay.txt \
  lake env leanexport PCNPStep2 > checks/phiclay.ndjson 2> checks/leanexport-PhiClay.err
ex=$?
log "END leanexport-PhiClay $(stamp) exit $ex"
if [[ -f checks/phiclay.ndjson ]]; then
  ls -l checks/phiclay.ndjson >> "$MASTER"
  wc -l checks/phiclay.ndjson >> "$MASTER"
  head -c 400 checks/phiclay.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PhiClay.err >> "$MASTER" || true
append_time checks/time-leanexport-PhiClay.txt

run_logged leanchecker-from-export-PhiClay lake env leanchecker --from-export checks/phiclay.ndjson || true
run_logged nanoda-PhiClay lake env nanoda_bin checks/nanoda-phiclay.json || true
run_logged lean4lean-PhiClay lake env lean4lean --import checks/phiclay.ndjson || true
run_logged con-leche-PhiClay lake env con-leche --progress=10s checks/phiclay.ndjson || true
run_logged con-ron-PhiClay lake env con-ron --progress=10s checks/phiclay.ndjson || true
run_logged leanchecker-paranoid-PhiClay lake env leanchecker-paranoid --from-export checks/phiclay.ndjson || true

# Known limit: non-fresh leanchecker --verbose may OOM (exit 137).
run_logged leanchecker-verbose-PhiClay lake env leanchecker --verbose PCNPStep2 || true

log "SUITE DONE $(stamp)"
