#!/bin/bash
# Checker suite for module PCNPStep2.Forcing (export + nanoda + con-leche + con-ron). Local only; no push.
# Local only; no push.
# Non-fresh leanchecker --verbose is attempted last: OOM is a known limit.
set -u
cd /workspace/artifacts/pnp_lean
MASTER=checks/suite-20261201-forcing.log
: > "$MASTER"
stamp() { date "+%Y-%m-%d %H:%M:%S %Z"; }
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
log "Target: PCNPStep2.Forcing (and its imports)"
log "HEAD: $(git rev-parse HEAD)"


log "=== leanexport-Forcing start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-Forcing.txt \
  lake env leanexport PCNPStep2.Forcing > checks/forcing.ndjson 2> checks/leanexport-Forcing.err
ex=$?
log "END leanexport-Forcing $(stamp) exit $ex"
if [[ -f checks/forcing.ndjson ]]; then
  ls -l checks/forcing.ndjson >> "$MASTER"
  wc -l checks/forcing.ndjson >> "$MASTER"
  head -c 400 checks/forcing.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-Forcing.err >> "$MASTER" || true
append_time checks/time-leanexport-Forcing.txt

run_logged nanoda-Forcing lake env nanoda_bin checks/nanoda-forcing.json || true
run_logged con-leche-Forcing lake env con-leche --progress=10s checks/forcing.ndjson || true
run_logged con-ron-Forcing lake env con-ron --progress=10s checks/forcing.ndjson || true


log "SUITE DONE $(stamp)"
