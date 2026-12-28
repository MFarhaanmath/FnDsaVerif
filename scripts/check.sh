#!/usr/bin/env bash
# Build, run the auditor (scripts/audit.py: frozen hashes, sorry, axioms, native_decide),
# run the executable tests and the Python cross-check. Exit 1 on any failure.
set -u
cd "$(dirname "$0")/.."
status=0
echo "== lake build"
lake build > logs/build.out 2>&1 || { echo "BUILD FAILED"; status=1; }
grep -v "module system" logs/build.out | tail -5
echo "== audit (frozen hashes, sorry, axioms, native_decide)"
python -I scripts/audit.py --build-log logs/build.out || { echo "AUDIT FAILED"; status=1; }
echo "== executable tests (T4)"
lake env lean test/ExecTests.lean > logs/exec_tests.out 2>&1 || status=1
grep '^#' logs/exec_tests.out
if grep -q 'error' logs/exec_tests.out; then echo "TEST FAILURE"; status=1; fi
python -I scripts/ntru_ref.py logs/exec_tests.out || status=1
echo "== VCVio outputs (link)"
lake env lean test/VCVioOutputs.lean 2>&1 | tee logs/vcvio_check.out | grep '^#'
if grep -qiE 'error|REJECTED' logs/vcvio_check.out; then echo "VCVIO CHECK FAILURE"; status=1; fi
python -I scripts/vcvio_sympy_check.py logs/vcvio_outputs.jsonl || status=1
echo "== status: $status"
exit $status
