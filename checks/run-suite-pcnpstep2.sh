#!/bin/bash
# Independent checker suite for lib PCNPStep2 (ClaySentence correspondence).
# Local only; no push.
# Non-fresh leanchecker --verbose is attempted last: OOM is a known limit.
set -u
cd /workspace/artifacts/pnp_lean
MASTER=checks/suite-20261202-pcnpstep2.log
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
log "Target: PCNPStep2 (new declarations in PCNPStep2/ClaySentence.lean)"
log "HEAD: $(git rev-parse HEAD)"

run_logged leanchecker-fresh-PCNPStep2 lake env leanchecker --fresh --verbose PCNPStep2 || true

log "=== leanexport-PCNPStep2 start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PCNPStep2.txt \
  lake env leanexport PCNPStep2 > checks/pcnpstep2.ndjson 2> checks/leanexport-PCNPStep2.err
ex=$?
log "END leanexport-PCNPStep2 $(stamp) exit $ex"
if [[ -f checks/pcnpstep2.ndjson ]]; then
  ls -l checks/pcnpstep2.ndjson >> "$MASTER"
  wc -l checks/pcnpstep2.ndjson >> "$MASTER"
  head -c 400 checks/pcnpstep2.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PCNPStep2.err >> "$MASTER" || true
append_time checks/time-leanexport-PCNPStep2.txt

run_logged leanchecker-from-export-PCNPStep2 lake env leanchecker --from-export checks/pcnpstep2.ndjson || true
run_logged nanoda-PCNPStep2 lake env nanoda_bin checks/nanoda-pcnpstep2.json || true
run_logged lean4lean-PCNPStep2 lake env lean4lean --import checks/pcnpstep2.ndjson || true
run_logged con-leche-PCNPStep2 lake env con-leche --progress=10s checks/pcnpstep2.ndjson || true
run_logged con-ron-PCNPStep2 lake env con-ron --progress=10s checks/pcnpstep2.ndjson || true
run_logged leanchecker-paranoid-PCNPStep2 lake env leanchecker-paranoid --from-export checks/pcnpstep2.ndjson || true

# Known limit: non-fresh leanchecker --verbose may OOM (exit 137).
run_logged leanchecker-verbose-PCNPStep2 lake env leanchecker --verbose PCNPStep2 || true

log "SUITE DONE $(stamp)"
