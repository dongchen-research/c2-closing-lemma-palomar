#!/bin/sh
# Run in a source checkout with Elan installed and the pinned Mathlib dependencies available.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build ClosingVerification Challenge Solution
lake env lean checks/Audit.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/C2StatementAudit.olean checks/C2StatementAudit.lean
export LEAN_NUM_THREADS=1
set -- $(cat checks/modules.txt)
lake env lean --run checks/Replay.lean "$@"
