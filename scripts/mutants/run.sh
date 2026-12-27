#!/usr/bin/env bash
# T5: run proof-side and test-side mutants; print a summary.
cd "$(dirname "$0")/../.."
python -I scripts/mutants/make_proof_mutants.py
for f in scripts/mutants/build/M*.lean; do
  name=$(basename "$f" .lean)
  errs=$(lake env lean "$f" 2>&1 | grep -E "^[^ ]*:[0-9]+:[0-9]+: error" )
  if [ -n "$errs" ]; then
    first=$(echo "$errs" | head -1 | sed -E 's/^[^:]*:([0-9]+):.*/\1/')
    decl=$(sed -n "1,${first}p" "$f" | grep -E "^(theorem|lemma|noncomputable def|def) " | tail -1 | awk '{print $2}')
    [ "$decl" = "def" ] && decl=$(sed -n "1,${first}p" "$f" | grep -E "^(theorem|lemma|noncomputable def|def) " | tail -1 | awk '{print $3}')
    echo "PROOF $name: FAILS ($(echo "$errs" | wc -l) errors; first in '$decl', line $first)"
  else
    echo "PROOF $name: still checks (NOT caught by proof)"
  fi
done
lake env lean scripts/mutants/ExecMutants.lean 2>&1 | grep -E "EXEC|error"
