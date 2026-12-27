#!/usr/bin/env bash
# Build, forbid sorry/admit/axiom/native_decide, print axioms of the main theorems.
set -u
cd "$(dirname "$0")/.."
status=0
echo "== lake build"; lake build || status=1
echo "== forbidden tokens"
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom ' FnDsaVerif FnDsaVerif.lean; then
  echo "FORBIDDEN TOKEN FOUND"; status=1
else echo "none"; fi
echo "== axioms"
out=$(lake env lean scripts/Axioms.lean 2>&1); echo "$out"
if echo "$out" | grep -q "depends on axioms" && \
   echo "$out" | grep "depends on axioms" | grep -vqE "^'[^']*' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$"; then
  echo "UNEXPECTED AXIOM"; status=1; fi
if echo "$out" | grep -q "error"; then status=1; fi
exit $status
