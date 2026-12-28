#!/usr/bin/env bash
# Proves the gate works: each planted violation must make scripts/check.sh fail,
# and the auditor must name the violation. Files are restored from git afterwards.
#   A. a temporary `sorry` in a library file (builds, with a warning)
#   B. a weakened frozen statement: ntruEq_of_checkNtru_ofInt8 gets an extra hypothesis
#      `(hgate : logn ≤ 3)` (it now covers only n ≤ 8); the term proof still goes through
#      and nothing downstream uses it, so the build passes and only the hash catches it.
set -u
cd "$(dirname "$0")/.."
A=FnDsaVerif/Mitaka.lean
B=FnDsaVerif/VCVio.lean
git diff --quiet -- "$A" "$B" || { echo "refusing: $A or $B has uncommitted changes"; exit 2; }
restore() { git checkout -q -- "$A" "$B"; }
trap restore EXIT
fail=0

run_case() {  # name, expected auditor message
  local name=$1 want=$2
  bash scripts/check.sh > "logs/gate_$name.out" 2>&1; local rc=$?
  if [ $rc -ne 0 ] && grep -q "$want" "logs/gate_$name.out"; then
    echo "case $name: check.sh exit $rc, auditor reported '$want'  -> GATE HOLDS"
  else
    echo "case $name: check.sh exit $rc, '$want' found: $(grep -c "$want" "logs/gate_$name.out")  -> GATE BROKEN"
    fail=1
  fi
  grep -E "^(SORRY|FROZEN|BUILD|AUDIT|audit:)" "logs/gate_$name.out" | sed 's/^/    /'
}

printf '\ntheorem gate_tmp_sorry : (1 : Nat) = 2 := sorry\n' >> "$A"
run_case A_sorry "SORRY"
restore

python -I - "$B" <<'EOF'
import sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read()
old = "theorem ntruEq_of_checkNtru_ofInt8 (logn : ℕ) (f g F G : Array Int8)\n"
assert s.count(old) == 1
s = s.replace(old, old + "    (hgate : logn ≤ 3)\n")
open(p, "w", encoding="utf-8", newline="\n").write(s)
EOF
run_case B_frozen "FROZEN STATEMENT CHANGED: FnDsa.VCVio.ntruEq_of_checkNtru_ofInt8"
restore

echo "== audit after restore"
python -I scripts/audit.py --skip-axioms | tail -1
exit $fail
