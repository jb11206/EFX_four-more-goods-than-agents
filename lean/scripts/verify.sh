#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
python3 scripts/build_playground.py --check
lake build --wfail
lake env leanchecker Playground
audit() {
  local file="$1" report
  report="$(lake env lean "$file")"
  printf '%s\n' "$report"
  AUDIT_OUTPUT="$report" python3 - <<'PY'
import os, re, sys
text = os.environ["AUDIT_OUTPUT"]
m = re.findall(r"'EFXExcessFour\.excess_four' depends on axioms:\s*\[([^\]]*)\]", text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(m) != 1 or {x.strip() for x in m[0].split(",")} != allowed:
    sys.exit("Missing endpoint or unexpected transitive axioms for excess_four")
PY
}
audit AuditModular.lean
audit AuditStandalone.lean
