# FnDsaVerif

Lean 4 + Mathlib formalisation of the key-generation core of FN-DSA (Falcon):
correctness of NTRUSolve over the tower ℤ[X]/(X^(2^k)+1), an executable solver
proved equal to it, and a proved-sound checker used to certify the outputs of
VCVio's `solve_NTRU`.

Roadmap and updates: <https://mfarhaanmath.github.io/FnDsaVerif/>

## Build

```sh
lake exe cache get
lake build
scripts/check.sh   # build + audit (frozen statements, no sorry, axioms) + tests
```

Toolchain: Lean v4.37.0, Mathlib v4.37.0.

## Layout

- `FnDsaVerif/` — the library (`NtruSolve`, `Tower`, `Solver`, `Coeffs`, `SolveList`,
  `VCVio`, `Mitaka`, `SizeBound`).
- `drafts/` — unreviewed Level-B statements against VCVio's code (not frozen).
- `frozen/` — sha256 hashes of approved theorem statements.
- `scripts/` — audit, attempt logger, gate test, mutants, benchmark generator.
- `benchmark/` — 60 proof tasks generated from the library.
- `REPORT.md` — current status, proved vs checked vs open.
