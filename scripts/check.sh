#!/usr/bin/env bash
# Build, forbid sorry/admit/axiom/native_decide, print axioms of the main theorems,
# run the executable tests and the Python cross-check. Exit 1 on any failure.
set -u
cd "$(dirname "$0")/.."
status=0
echo "== lake build"; lake build 2>&1 | grep -v "module system" || true
lake build >/dev/null 2>&1 || { echo "BUILD FAILED"; status=1; }
echo "== forbidden tokens"
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom ' FnDsaVerif FnDsaVerif.lean test; then
  echo "FORBIDDEN TOKEN FOUND"; status=1
else echo "none"; fi
echo "== axioms"
out=$(lake env lean scripts/Axioms.lean 2>&1); echo "$out"
if echo "$out" | grep "depends on axioms" | \
   grep -vqE "^'[^']*' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$"; then
  echo "UNEXPECTED AXIOM"; status=1; fi
if echo "$out" | grep -q "error"; then echo "AXIOM CHECK ERROR"; status=1; fi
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
