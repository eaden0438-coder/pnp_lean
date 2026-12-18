#!/bin/bash
# Full PCNP + PCNPBridge + MillenniumBridge independent checker suite.
# Local only; no push.
set -u
cd /workspace/artifacts/pnp_lean
MASTER=checks/suite-20261201-b3.log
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

run_logged leanchecker-verbose-PCNP-b3 lake env leanchecker --verbose PCNP || true
run_logged leanchecker-fresh-PCNP-b3 lake env leanchecker --fresh --verbose PCNP || true

log "=== leanexport-PCNP-b3 start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PCNP-b3.txt \
  lake env leanexport PCNP > checks/pcnp.ndjson 2> checks/leanexport-PCNP-b3.err
ex=$?
log "END leanexport-PCNP-b3 $(stamp) exit $ex"
if [[ -f checks/pcnp.ndjson ]]; then
  ls -l checks/pcnp.ndjson >> "$MASTER"
  wc -l checks/pcnp.ndjson >> "$MASTER"
  head -c 400 checks/pcnp.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PCNP-b3.err >> "$MASTER" || true
append_time checks/time-leanexport-PCNP-b3.txt

run_logged leanchecker-from-export-PCNP-b3 lake env leanchecker --from-export checks/pcnp.ndjson || true
run_logged nanoda-PCNP-b3 lake env nanoda_bin checks/nanoda.json || true
run_logged lean4lean-PCNP-b3 lake env lean4lean --import checks/pcnp.ndjson || true
run_logged con-leche-PCNP-b3 lake env con-leche --progress=10s checks/pcnp.ndjson || true
run_logged con-ron-PCNP-b3 lake env con-ron --progress=10s checks/pcnp.ndjson || true
run_logged leanchecker-paranoid-PCNP-b3 lake env leanchecker-paranoid --from-export checks/pcnp.ndjson || true

# PCNPBridge
run_logged leanchecker-verbose-PCNPBridge-b3 lake env leanchecker --verbose PCNPBridge || true
run_logged leanchecker-fresh-PCNPBridge-b3 lake env leanchecker --fresh --verbose PCNPBridge || true

log "=== leanexport-PCNPBridge-b3 start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-PCNPBridge-b3.txt \
  lake env leanexport PCNPBridge > checks/pcnpbridge.ndjson 2> checks/leanexport-PCNPBridge-b3.err
ex=$?
log "END leanexport-PCNPBridge-b3 $(stamp) exit $ex"
if [[ -f checks/pcnpbridge.ndjson ]]; then
  ls -l checks/pcnpbridge.ndjson >> "$MASTER"
  wc -l checks/pcnpbridge.ndjson >> "$MASTER"
  head -c 400 checks/pcnpbridge.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-PCNPBridge-b3.err >> "$MASTER" || true
append_time checks/time-leanexport-PCNPBridge-b3.txt

run_logged leanchecker-from-export-PCNPBridge-b3 lake env leanchecker --from-export checks/pcnpbridge.ndjson || true
run_logged nanoda-PCNPBridge-b3 lake env nanoda_bin checks/nanoda-bridge.json || true
run_logged lean4lean-PCNPBridge-b3 lake env lean4lean --import checks/pcnpbridge.ndjson || true
run_logged con-leche-PCNPBridge-b3 lake env con-leche --progress=10s checks/pcnpbridge.ndjson || true
run_logged con-ron-PCNPBridge-b3 lake env con-ron --progress=10s checks/pcnpbridge.ndjson || true
run_logged leanchecker-paranoid-PCNPBridge-b3 lake env leanchecker-paranoid --from-export checks/pcnpbridge.ndjson || true


# MillenniumBridge
run_logged leanchecker-verbose-MillenniumBridge-b3 lake env leanchecker --verbose MillenniumBridge || true
run_logged leanchecker-fresh-MillenniumBridge-b3 lake env leanchecker --fresh --verbose MillenniumBridge || true

log "=== leanexport-MillenniumBridge-b3 start $(stamp) ==="
python3 checks/run_timed.py -o checks/time-leanexport-MillenniumBridge-b3.txt \
  lake env leanexport MillenniumBridge > checks/millennium.ndjson 2> checks/leanexport-MillenniumBridge-b3.err
ex=$?
log "END leanexport-MillenniumBridge-b3 $(stamp) exit $ex"
if [[ -f checks/millennium.ndjson ]]; then
  ls -l checks/millennium.ndjson >> "$MASTER"
  wc -l checks/millennium.ndjson >> "$MASTER"
  head -c 400 checks/millennium.ndjson | tr '\n' ' ' >> "$MASTER"
  echo >> "$MASTER"
fi
cat checks/leanexport-MillenniumBridge-b3.err >> "$MASTER" || true
append_time checks/time-leanexport-MillenniumBridge-b3.txt

run_logged leanchecker-from-export-MillenniumBridge-b3 lake env leanchecker --from-export checks/millennium.ndjson || true
run_logged nanoda-MillenniumBridge-b3 lake env nanoda_bin checks/nanoda-millennium.json || true
run_logged lean4lean-MillenniumBridge-b3 lake env lean4lean --import checks/millennium.ndjson || true
run_logged con-leche-MillenniumBridge-b3 lake env con-leche --progress=10s checks/millennium.ndjson || true
run_logged con-ron-MillenniumBridge-b3 lake env con-ron --progress=10s checks/millennium.ndjson || true
run_logged leanchecker-paranoid-MillenniumBridge-b3 lake env leanchecker-paranoid --from-export checks/millennium.ndjson || true

log "SUITE DONE $(stamp)"
