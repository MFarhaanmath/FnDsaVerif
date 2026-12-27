#!/usr/bin/env python3
"""Independent sympy re-check of VCVio solve_NTRU outputs (logs/vcvio_outputs.jsonl):
f*G - g*F == q mod X^n + 1, and |coefficients| <= 127 for F, G. Exit 1 on mismatch."""
import json, sys
from sympy import Poly, ZZ, symbols
X = symbols("x"); Q = 12289
cases = [json.loads(l) for l in open(sys.argv[1] if len(sys.argv) > 1 else "logs/vcvio_outputs.jsonl",
                                     encoding="utf-8") if l.startswith("{")]
P = lambda l: Poly(list(reversed(l)), X, domain=ZZ)
bad = 0
for c in cases:
    n = 2 ** c["logn"]
    lhs = (P(c["f"]) * P(c["G"]) - P(c["g"]) * P(c["F"])).rem(Poly(X**n + 1, X, domain=ZZ))
    small = max(map(abs, c["F"] + c["G"])) <= 127
    if lhs != Poly(Q, X, domain=ZZ) or not small:
        bad += 1; print("MISMATCH logn", c["logn"])
print(f"sympy: {len(cases) - bad}/{len(cases)} VCVio outputs satisfy fG - gF = q with |F|,|G| <= 127")
sys.exit(1 if bad else 0)
