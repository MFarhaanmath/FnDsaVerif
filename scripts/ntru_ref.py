#!/usr/bin/env python3
"""Independent reference for T4 (sympy).

Reads the JSON lines printed by `lake env lean test/ExecTests.lean` and, for every case:
  1. regenerates the same random (f, g) stream (same LCG) and checks that the solved
     pairs are exactly the first 20 pairs with gcd(Res(f, X^n+1), Res(g, X^n+1)) = 1;
  2. checks the Lean iterated field norm against sympy's resultant;
  3. checks f*G - g*F == q  mod X^n + 1 with sympy polynomial arithmetic;
  4. re-solves with an independent Python NTRUSolve (same algorithm, Lean's
     Int.gcdA/Int.gcdB convention, reduction multiplier 0) and compares (F, G) exactly.
Exit code 1 on any mismatch.

usage: python scripts/ntru_ref.py logs/exec_tests.out
"""
import json
import sys

from sympy import Poly, ZZ, resultant, symbols

X = symbols("x")
Q = 12289
M64 = 2 ** 64


def lcg(s):
    return (s * 6364136223846793005 + 1442695040888963407) % M64


def rand_list(m, s):
    out = []
    for _ in range(m):
        s = lcg(s)
        out.append(((s >> 33) % 7) - 3)
    return out, s


# --- Lean's Nat.xgcd / Int.gcdA / Int.gcdB -------------------------------------------
def nat_xgcd(x, y):
    r, s, t, r2, s2, t2 = x, 1, 0, y, 0, 1
    while r != 0:
        qq = r2 // r
        r, s, t, r2, s2, t2 = r2 % r, s2 - qq * s, t2 - qq * t, r, s, t
    return s2, t2  # (gcdA, gcdB)


def int_gcdA(m, n):
    a = nat_xgcd(abs(m), abs(n))[0]
    return a if m >= 0 else -a


def int_gcdB(m, n):
    b = nat_xgcd(abs(m), abs(n))[1]
    return b if n >= 0 else -b


# --- negacyclic arithmetic on coefficient lists ---------------------------------------
def to_poly(l):
    return Poly(list(reversed(l)) if l else [0], X, domain=ZZ)


def modulus(n):
    return Poly(X ** n + 1, X, domain=ZZ)


def from_poly(p, n):
    c = list(reversed(p.all_coeffs()))
    return [int(v) for v in c] + [0] * (n - len(c))


def nmul(a, b, n):
    return from_poly((to_poly(a) * to_poly(b)).rem(modulus(n)), n)


def nsub(a, b):
    return [u - v for u, v in zip(a, b)]


def field_norm(l):
    n = len(l)
    a, b = l[0::2], l[1::2]
    a2, b2 = nmul(a, a, n // 2), nmul(b, b, n // 2)
    xb2 = [-b2[-1]] + b2[:-1]  # X * b^2 mod X^(n/2) + 1
    return nsub(a2, xb2)


def iota(l):
    out = []
    for c in l:
        out += [c, 0]
    return out


def sigma(l):
    return [c if i % 2 == 0 else -c for i, c in enumerate(l)]


def solve(f, g):
    n = len(f)
    if n == 1:
        a, b = f[0], g[0]
        from math import gcd
        if gcd(a, b) != 1:
            return None
        return [-Q * int_gcdB(a, b)], [Q * int_gcdA(a, b)]
    r = solve(field_norm(f), field_norm(g))
    if r is None:
        return None
    Fp, Gp = r
    return nmul(iota(Fp), sigma(g), n), nmul(iota(Gp), sigma(f), n)


def res(l, n):
    return int(resultant(to_poly(l).as_expr(), X ** n + 1, X))


def main(path):
    cases = [json.loads(line) for line in open(path, encoding="utf-8") if line.startswith("{")]
    bad = 0
    by_logn = {}
    for c in cases:
        by_logn.setdefault(c["logn"], []).append(c)
    from math import gcd
    for logn, cs in sorted(by_logn.items()):
        n = 2 ** logn
        # 1. regenerate the stream
        s, expected = logn * 7919, []
        while len(expected) < len(cs):
            f, s = rand_list(n, s)
            g, s = rand_list(n, s)
            if gcd(res(f, n), res(g, n)) == 1:
                expected.append((f, g))
        ok_stream = all((c["f"], c["g"]) == e for c, e in zip(cs, expected))
        n_res = n_eq = n_same = 0
        for c in cs:
            f, g, F, G = c["f"], c["g"], c["F"], c["G"]
            # 2. resultants
            if [res(f, n)] == c["resf"] and [res(g, n)] == c["resg"]:
                n_res += 1
            else:
                print(f"MISMATCH resultant n={n} f={f}")
            # 3. the NTRU equation
            lhs = (to_poly(f) * to_poly(G) - to_poly(g) * to_poly(F)).rem(modulus(n))
            if lhs == Poly(Q, X, domain=ZZ):
                n_eq += 1
            else:
                print(f"MISMATCH equation n={n} f={f} g={g}")
            # 4. independent solver
            r = solve(f, g)
            if r is not None and r[0] == F and r[1] == G:
                n_same += 1
            else:
                print(f"MISMATCH solver output n={n} f={f} g={g}")
        line = (f"n={n:2d}: {len(cs)} cases | stream {'ok' if ok_stream else 'MISMATCH'} | "
                f"resultant {n_res}/{len(cs)} | fG-gF=q {n_eq}/{len(cs)} | same (F,G) {n_same}/{len(cs)}")
        print(line)
        bad += (not ok_stream) + (len(cs) - n_res) + (len(cs) - n_eq) + (len(cs) - n_same)
    print("ALL OK" if bad == 0 else f"{bad} MISMATCHES")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "logs/exec_tests.out"))
