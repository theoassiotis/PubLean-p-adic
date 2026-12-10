#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 verification/check.py
lake build
lake build LeanPadic.Draft.Statements PadicComparator.Solution PadicComparator.Appendix.Solution
mkdir -p .lake/release-verification
lake env lean verification/Check.lean 2>&1 | tee .lake/release-verification/axioms.log
python3 verification/check.py --axiom-log .lake/release-verification/axioms.log
