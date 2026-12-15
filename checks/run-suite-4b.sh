#!/bin/bash
# Full PCNP + PCNPBridge independent checker suite. Local only; no push.
set -u
cd /workspace/artifacts/pnp_lean
MASTER=checks/suite-20261201-4b.log
: > "$MASTER"
stamp() { date '+%Y-%m-%d %H:%M:%S CST'; }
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
  # run_logged NAME -- cmd...
  # stdout+stderr of cmd go to checks/NAME.out
  local name="$1"; shift
  local out="checks/${name}.out"
  local tfile="checks/time-${name}.txt"
  log "=== $name start $(stamp) ==="
  python3 checks/run_timed.py -o "$tfile" "$@" > "$out" 2>&1
  local ex=$?
  log "END $name $(stamp) exit $ex"
  echo "--- output (trimmed) ---" >> "$MASTER"
  # keep last 40 lines that are not import-module warnings
  grep -v 'warning:.*imports `' "$out" | tail -40 >> "$MASTER" || tail -20 "$out" >> "$MASTER"
  append_time "$tfile"
  return $ex
}

log "SUITE START $(stamp)"

run_logged leanchecker-verbose-PCNP-4b lake env leanchecker --verbose PCNP || true
run_logged leanchecker-fresh-PCNP-4b lake env leanchecker --fresh --verbose PCNP || true

log "=== leanexport-PCNP-4b start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PCNP-4b.txt \
  lake env leanexport PCNP > checks/pcnp.ndjson 2> checks/leanexport-PCNP-4b.err
ex=$?
log "END leanexport-PCNP-4b $(stamp) exit $ex"
if [[ -f checks/pcnp.ndjson ]]; then
  ls -l checks/pcnp.ndjson >> "$MASTER"
  wc -l checks/pcnp.ndjson >> "$MASTER"
  head -c 400 checks/pcnp.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PCNP-4b.err >> "$MASTER" || true
append_time checks/time-leanexport-PCNP-4b.txt

run_logged leanchecker-from-export-PCNP-4b lake env leanchecker --from-export checks/pcnp.ndjson || true
run_logged nanoda-PCNP-4b lake env nanoda_bin checks/nanoda.json || true
run_logged lean4lean-PCNP-4b lake env lean4lean --import checks/pcnp.ndjson || true
run_logged con-leche-PCNP-4b lake env con-leche --progress=10s checks/pcnp.ndjson || true
run_logged con-ron-PCNP-4b lake env con-ron --progress=10s checks/pcnp.ndjson || true
run_logged leanchecker-paranoid-PCNP-4b lake env leanchecker-paranoid --from-export checks/pcnp.ndjson || true

# PCNPBridge
run_logged leanchecker-verbose-PCNPBridge-4b lake env leanchecker --verbose PCNPBridge || true
run_logged leanchecker-fresh-PCNPBridge-4b lake env leanchecker --fresh --verbose PCNPBridge || true

log "=== leanexport-PCNPBridge-4b start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PCNPBridge-4b.txt \
  lake env leanexport PCNPBridge > checks/pcnpbridge.ndjson 2> checks/leanexport-PCNPBridge-4b.err
ex=$?
log "END leanexport-PCNPBridge-4b $(stamp) exit $ex"
if [[ -f checks/pcnpbridge.ndjson ]]; then
  ls -l checks/pcnpbridge.ndjson >> "$MASTER"
  wc -l checks/pcnpbridge.ndjson >> "$MASTER"
  head -c 400 checks/pcnpbridge.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PCNPBridge-4b.err >> "$MASTER" || true
append_time checks/time-leanexport-PCNPBridge-4b.txt

run_logged leanchecker-from-export-PCNPBridge-4b lake env leanchecker --from-export checks/pcnpbridge.ndjson || true
run_logged nanoda-PCNPBridge-4b lake env nanoda_bin checks/nanoda-bridge.json || true
run_logged lean4lean-PCNPBridge-4b lake env lean4lean --import checks/pcnpbridge.ndjson || true
run_logged con-leche-PCNPBridge-4b lake env con-leche --progress=10s checks/pcnpbridge.ndjson || true
run_logged con-ron-PCNPBridge-4b lake env con-ron --progress=10s checks/pcnpbridge.ndjson || true
run_logged leanchecker-paranoid-PCNPBridge-4b lake env leanchecker-paranoid --from-export checks/pcnpbridge.ndjson || true

log "SUITE DONE $(stamp)"
