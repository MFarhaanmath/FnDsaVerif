# NOTES

## Environment (2026-12-28)
- Lean `v4.38.0-rc2`, Mathlib `6da0f12`. elan lives on `F:\elan`.
- Build output is on F: — `.lake` is a junction to `F:\FnDsaVerif-build\.lake`; the Mathlib
  download cache is `F:\mathlib-cache` (user env var `MATHLIB_CACHE_DIR`).
- `vendor/VCV-io` (read-only clone, commit `f245a81`, Lean `v4.37.0`, Mathlib `b19a33d`);
  its `.lake` is a junction to `F:\VCV-io-build\.lake`. Only
  `LatticeCrypto.Falcon.Concrete.NTRUSolver` (and its imports) was built. No VCVio source
  was modified; the harness lives in `vcvio_link/`.
- `scripts/check.sh` = build + forbidden-token grep + `#print axioms` + T4 tests + Python
  cross-check + VCVio-output certification.

## VCVio status (T1)
Surveyed `LatticeCrypto/Falcon/` at `f245a81` and all 1573 issues/PRs (GitHub API).

**Defined**
- Rings: `Falcon.Rq n` (= `NegacyclicRing (ZMod 12289)` polys), `IntPoly n` (`Poly ℤ n`,
  coefficient vectors), `negacyclicMul`, `intPolyMul` (`Arithmetic.lean`).
- FFT: `FFTStages.lean`, `PackedFFT.lean` (29 + 30 theorems), NTT `Concrete/NTT.lean`
  (42 theorems, "NTT laws for the in-place butterfly loops", PR #1056).
- Field norm: only executable — `make_fg_step` (RNS+NTT, `N(f)[j] = f[2j]·f[2j+1]` in NTT
  domain) and private `PolyBigInt.fieldNormNTT`. **No mathematical definition of the field
  norm and no norm law.**
- NTRU solver: `Concrete/NTRUSolver.lean` (801 lines), a faithful port of c-fn-dsa
  `kgen_ntru.c` (`make_fg_*`, `solve_NTRU_deepest/intermediate/depth0`, `solve_NTRU`,
  `check_ortho_norm`). Stubs were ported in #803 (closes #237); keygen matches c-fn-dsa
  byte for byte (`LatticeCryptoTest/Falcon/KeyGenDiff.lean`, which also *tests*
  `f·G - g·F = q`).
- Spec: `Scheme.ntruEquation f g F G : intPolyMul f G - intPolyMul g F = intPolyConst q`,
  `validKeyPair` (decides it).

**Proved**: nothing about NTRUSolve. `NTRUSolver.lean` has 0 theorems. Coset/Scheme prove
consequences *assuming* `ntruEquation` (e.g. `F·h = G` from a valid key, `Coset.lean:206`).

**sorry**: none in `LatticeCrypto/` (grep).

**Does anyone prove fG − gF = q or the norm law?** No — not in the code, not in any
open/closed issue or PR (searched: NTRU, field norm, falcon, keygen, solver, resultant,
babai). So T2 was not skipped.

## The link: `solve_correct` ↔ VCVio `NTRUSolver.lean`
Importing VCVio is impossible here (toolchain/Mathlib mismatch) and VCVio has no theorem
to connect to, so the link is:
1. **Proof, abstract → concrete.** `Tower.level` instantiates `TowerLevel` for
   `ℤ[X]/(X^(2^k)+1)`; `falconSolve_correct` (T3) is `solve_correct` on it.
2. **Proof, concrete → executable.** `Coeffs.checkNtru` (executable) with
   `checkNtru_sound`, and an executable solver `solveL` with `solveL_correct` (proved via
   `toR_normL`, `toR_iotaL`, `toR_sigmaL` refining `N`, `ι`, `σ`).
3. **Execution, VCVio → proved spec.** `vcvio_link/RunSolver.lean` runs VCVio's
   `solve_NTRU` (logn 2–10, 40 samples each); `test/VCVioOutputs.lean` certifies every
   output with `checkNtru` (`vcvio_output_sound`): **67/67 certified**, sympy agrees.
   Stage table: docstring of `FnDsaVerif/VCVioLink.lean`.

**Gap (for a human):** a real refinement proof "VCVio `solve_NTRU` = `solveL` up to
reduction" needs specs for `BigInt31`/RNS/CRT and NTT arithmetic. Suggested route:
prove `make_fg_step` computes `normL` modulo each small prime (NTT laws already exist in
VCVio), then CRT. Would have to live in VCVio (or after a toolchain bump here).

Harness note: the Irwin–Hall sampler in `RunSolver.lean` has integer half-width, so at
logn = 9 it gives σ ≈ 2.8 instead of ≈ 4.05 and VCVio's solver rejected all 40 samples
(its |F|,|G| ≤ 127 guard). Not a bug in either solver; logn = 10 got 5/40.

## Design notes
- `N` is defined on a chosen representative (`rep`, via `AdjoinRoot.mk_surjective`).
  `hN` holds for any representative; `N_mk` proves independence of the choice, so `N`
  *is* the even/odd formula `a² − X·b²`.
- Level 0: `R0Equiv : R 0 ≃ₐ[ℤ] ℤ` (evaluation at X = −1). The base solver goes through it.
- `ι`, `σ` are built as `ℤ`-algebra maps (`AdjoinRoot.liftAlgHom`) so `AdjoinRoot.algHom_ext`
  gives `σ ∘ ι = ι` and `σ ∘ σ = id` from their values on the root.

## T5. Spec faithfulness: planted bugs (metric O4)
`bash scripts/mutants/run.sh` (output: `logs/mutants.out`). Proof side: the bug is planted
in a copy of the real source (`make_proof_mutants.py`) and the file is recompiled. Test
side: the same bug in the executable solver (`ExecMutants.lean`), on 4×30 random pairs
(logn 1–4), with reduction k = 0 and with a nonzero scalar k.

| Mutant | Planted in | Proof (T3 chain) | Test k = 0 | Test k = scalar | Caught? |
|---|---|---|---|---|---|
| M0 original (control) | — | checks | 0/81 fail | 0/81 fail | — (no false alarm) |
| M1 wrong σ sign (X ↦ X) | `Tower.σA` | fails at `σA_x` | 80/81 fail | 80/81 fail | yes, both |
| M2 N f = a² + X·b² | `Tower.normPoly` | fails at `ι_mk_normPoly` (→ `hN`) | 33/34 fail | 33/34 fail | yes, both |
| M3 no σ in the lift | `solve` (copy of NTRUSolve) | fails at `solve_correct` | 80/81 fail | 80/81 fail | yes, both |
| M4 F and G swapped | `solve` | fails at `solve_correct` | 81/81 fail | 81/81 fail | yes, both |
| M5 k applied only to F | `solve` | fails at `solve_correct` | **0/81 fail** | 81/81 fail | proof yes; test only with k ≠ 0 |

Findings
- **T4 as first specified (k = 0) cannot see M5** (F − 0·f = F). Fixed: `test/ExecTests.lean`
  now also runs a nonzero scalar reduction (`redScalar`, 80/80 pass, all 80 outputs
  changed by k). The proof catches M5 regardless, because `solve_correct` quantifies over
  every `red`.
- M1 is caught on the proof side at `σA_x`, whose *statement* fixes σ(X) = −X; Lean keeps
  elaborating later proofs against that stated type, so `hN` itself does not re-fail. The
  test side confirms σ = id really breaks the equation (80/81).
- The surviving 1/81 for M1/M3 is a logn = 1 pair whose odd coefficients make σ g = g
  irrelevant; M2 changes the norms, so fewer pairs are solvable (34 instead of 81).

## T7. Stretch
### Babai size bound (`FnDsaVerif/SizeBound.lean`)
Stated over `K n = ℚ[X]/(X^(2^n)+1)` with coefficient norms from
`AdjoinRoot.powerBasis'`:
- `GramSchmidtIdentity` — `(F − μf)·D = −q·g*`, `(G − μg)·D = q·f*` where
  `D = ff* + gg*`, `μD = Ff* + Gg*`. **Proved** (`gramSchmidtIdentity_holds`, two
  `linear_combination`s), since it is pure algebra.
- `BabaiSizeBound` — if `‖μ − k‖∞ ≤ 1/2` then
  `‖(F − kf, G − kg)‖₂ ≤ ‖(F − μf, G − μg)‖₂ + (2^n/2)·‖(f, g)‖₂`. **Stated only** (a `Prop`).

Proof plan for `BabaiSizeBound`:
1. `F − kf = (F − μf) + (μ − k)f` (ring), same for G; triangle inequality for the pair
   ℓ2 norm (`l2pair` is the Euclidean norm of `Fin dim ⊕ Fin dim → ℝ`; transport via
   `EuclideanSpace` / `PiLp` to get `norm_add_le`).
2. Multiplication by `root^i` permutes coefficients up to sign (from
   `root^(2^n) = −1`, `rootQ_pow`), so it is an isometry for the coefficient norm;
   lemma: `coeffK (root * a) i = ± coeffK a (i − 1 mod N)` via
   `AdjoinRoot.powerBasis'` + `modByMonic` of `X * p`.
3. Write `c = μ − k = Σ cᵢ rootⁱ`; `‖c·(f,g)‖ ≤ Σ |cᵢ|·‖(f,g)‖ ≤ N·‖c‖∞·‖(f,g)‖ ≤ (N/2)‖(f,g)‖`.
4. Optional sharpening to Falcon's actual bound: use `GramSchmidtIdentity` to rewrite
   the first term as `q·‖(g*, f*)/D‖` (needs `K n` a field: irreducibility of the
   cyclotomic polynomial `X^(2^n)+1` over ℚ — Mathlib `cyclotomic` + `cyclotomic_eq_X_pow_add_one`?
   to check) and `‖a*‖ = ‖a‖`.
Not in scope: building `adj` as a ring hom (`X ↦ −X^(N−1)`); the statement takes any map
with `IsAdjoint`, which is enough for both statements.

### Mitaka (`FnDsaVerif/Mitaka.lean`)
Mitaka keygen = Falcon NTRUSolve on the same tower; differences are the (f, g)
distribution, the α quality filter and the signer — none touch the completion step.
All four Mitaka theorems are one-line reuses:
`mitakaKeyGenCore_correct := falconSolve_correct`,
`mitakaKeyGenCore_isSome_iff := falconSolve_isSome_iff`,
`mitakaKeyGenCoreL_correct := solveL_correct`.
**Reused unchanged: 18 named results/definitions** (`NtruEq`, `TowerLevel`, `solve`,
`reduce_preserves`, `base_case`, `lift_preserves`, `solve_correct`, `Tower.level`, `hN`,
`baseSolver`, `baseSolver_correct`, `falconSolve`, `falconSolve_correct`,
`falconSolve_isSome_iff`, `falconSolve_exists`, `solveL`, `solveL_correct`,
`checkNtru_sound`); transitively every one of the 60 library lemmas. New proof
obligations for Mitaka keygen correctness: **0**. Out of scope: Mitaka's non-power-of-two
parameter sets (different tower).
