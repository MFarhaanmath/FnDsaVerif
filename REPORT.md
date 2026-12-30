# Session report — handoff #2 (tasks 1–3; task 4 not started)

The previous report is in `REPORT_overnight.md`. Its metrics (62% reuse, 5/5 planted bugs,
60-task benchmark) were **not re-run** this session and stay unverified.

## What was done

| # | Task | Result | Commit |
|---|------|--------|--------|
| 1 | Pin to VCVio's toolchain | `lean-toolchain` v4.37.0, Mathlib tag `v4.37.0` = `b19a33d` (VCVio's rev). **No breakages**: 4833 jobs, 0 errors, 0 warnings other than the module-system notice. `check.sh` status 0. | `058044e` |
| 2 | Auditor + logger, gate proven | `scripts/audit.py`, `scripts/log_attempt.py`, `scripts/test_gate.sh`; `check.sh` fails on any audit violation. Both planted violations fail `check.sh`. | `5f3ece7` |
| 3 | Draft Level-B statements, layers 1 and 3 | `drafts/LevelB.lean`: 19 statements, `:= sorry`, **not frozen**. Elaborates against VCVio's real definitions with 0 errors. Counterexample finder: 0 counterexamples. | this commit |
| 4 | Proofs | **Not started**, waiting on your review and freeze. | — |

## Proved vs checked vs open

- **Proved** (unchanged since last session; re-audited on v4.37.0, axioms ⊆ {propext, Classical.choice, Quot.sound} for all 26 checked names):
  - `solve_correct`, `lift_preserves`, `reduce_preserves`, `base_case`
  - `Tower.hN`, `falconSolve_correct`, `falconSolve_isSome_iff`
  - `checkNtru_sound`, `solveL_correct`, `vcvio_output_sound`
  - Mitaka keygen, `gramSchmidtIdentity_holds`
- **Checked, not proved:**
  - Level A, per output: 67/67 VCVio `solve_NTRU` outputs, n = 4…1024 (n = 512 was not sampled).
  - The 19 Level-B drafts, on random inputs (table below).
- **Open:**
  - Level B: every draft is `sorry`. Layers 2 (RNS/CRT), 4 (norm/lift) and 5 (reduction) have no statements yet.
  - Level C (refinement) and the Babai size bound (stated as a Prop only).

## Guide to the 28 frozen statements (for your approval)

**What you are approving.** For each entry, check that the plain-English line matches
what you want the project to claim. You are approving the *statement*, not the proof.
Once you approve one, the auditor stops anyone (me included) from changing its text
without failing `check.sh`. To see the exact frozen text of any entry, run
`python scripts/audit.py --show <name>`.

**One caveat before you start.** Some frozen statements use helper definitions that are
*not* frozen themselves: `embed`, `conj`, `normPoly`, `rep`, `bottom`, `iterNorm`,
`towerRingZeroEquiv`, `add`/`sub`/`smul`/`mulX`/`const`, `normList`/`embedList`/
`conjList`/`baseSolveList`, `ofInt8`, `falconModulus`, `MitakaParams`/`keyGenCore`/
`keyGenCoreList`, and `K`/`toK`/`l2Pair`/`lInf`/`IsAdjoint`. Editing one of them changes
what the frozen statements mean, and the hash check would not catch it. They are listed
under each group below. My recommendation is to freeze them too once you've read them;
say the word and I'll add them.

### 1. The core claim: the abstract algorithm (`NtruSolve.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `NtruEq q f g F G` | def | **The NTRU equation** `f·G − g·F = q`, in any commutative ring. Everything else is about producing `F, G` that satisfy this. |
| `TowerLevel S R` | def | **One step down the tower**: a small ring `S` inside a big ring `R`, with an `embed` map `S → R`, a conjugation `conj` on `R`, and a norm `R → S`. Also bundles the law `embed (norm f) = f · conj f`: that law is the one fact the proof needs. |
| `solve` | def | **The NTRUSolve recursion**: at level 0, call a base solver. At level n+1, push `f, g` down by the norm, solve there, lift the answer back up as `F = embed F' · conj g` and `G = embed G' · conj f`, then subtract `k·f, k·g` for a reduction multiplier `k` chosen by an arbitrary function `red`. |
| `NtruEq.reduce` | theorem | **Reduction never breaks correctness**: if `(F, G)` solves the equation, so does `(F − k·f, G − k·g)` for *any* `k`. So Babai rounding (float or fixed point) can only affect how short the keys are, never whether they are correct. |
| `NtruEq.of_bezout` | theorem | **The base case over ℤ**: if `u·f + v·g = 1` then `F = −q·v, G = q·u` solves the equation. |
| `NtruEq.lift` | theorem | **Lifting preserves correctness**: a solution for the norms at the lower level, lifted as in `solve`, is a solution at the upper level. |
| `ntruEq_of_solve_eq_some` | theorem | **Main abstract theorem**: if the base solver is correct, then whenever `solve` returns `some (F, G)`, the pair satisfies the NTRU equation. Holds for every depth `n` and every `red`. |

### 2. The actual rings ℤ[X]/(X^(2^k)+1) (`Tower.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `towerPoly k` | def | The polynomial `X^(2^k) + 1`. |
| `TowerRing k` | def | The ring ℤ[X]/(X^(2^k)+1). Falcon-512 is `TowerRing 9`, Falcon-1024 is `TowerRing 10`. |
| `fieldNorm k f` | def | **The field norm** from level k+1 down to level k. Split `f(X) = a(X²) + X·b(X²)`; the norm is `a² − X·b²`. |
| `embed_fieldNorm` | theorem | **The norm law** (formerly `hN`): `embed (fieldNorm f) = f · conj f`, where `conj` sends `X ↦ −X`. |
| `towerLevel k` | def | Packages `embed`, `conj`, `fieldNorm` and the norm law into a `TowerLevel`, so the abstract theorem applies to the real rings. |

Unfrozen helpers used here: `embed` (`X ↦ X²`), `conj` (`X ↦ −X`), `normPoly` (`a² − X·b²`
on polynomials), `rep` (some polynomial representing `f`; the norm is proved not to depend
on which one).

### 3. Falcon's solver (`Solver.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `baseSolver q f g` | def | At level 0 (`TowerRing 0 ≅ ℤ`, since X = −1): if `gcd(f, g) = 1`, return the Bézout solution, otherwise fail. |
| `falconSolve q red n f g` | def | `solve` instantiated with the real tower and `baseSolver`. |
| `ntruEq_of_falconSolve_eq_some` | theorem | **Falcon solver is correct**: if it returns `(F, G)` then `f·G − g·F = q` in ℤ[X]/(X^(2^n)+1). |
| `isSome_falconSolve_iff` | theorem | **It succeeds exactly when it should**: it returns an answer if and only if, after taking the norm all the way down to ℤ, the two integers are coprime. Whatever `red` does. |

Unfrozen helpers: `bottom n f` (norm all the way down, read as an integer), `iterNorm`,
`towerRingZeroEquiv` (the identification `TowerRing 0 ≅ ℤ`).

### 4. Executable coefficient lists (`Coeffs.lean`, `SolveList.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `toTowerRing n cs` | def | Reads a list of integers `[c₀, c₁, …]` as the ring element `c₀ + c₁X + …`. This is the bridge between "code" and "maths". |
| `mul` | def | Schoolbook polynomial multiplication on lists, wrapping around with `X^(2^n) = −1`. |
| `checkNtru n q f g F G` | def | **The executable checker**: all four lists have length `2^n`, and `f·G − g·F` computed with `mul`/`sub` equals the constant `q`. |
| `ntruEq_of_checkNtru` | theorem | **Checker is sound**: if `checkNtru` says `true`, the NTRU equation really holds in the ring. This is what made the 67/67 VCVio certifications trustworthy. |
| `solveList` | def | The same recursion as `solve`, but on lists, so it actually runs. |
| `ntruEq_of_solveList_eq_some` | theorem | **Executable solver is correct**: for inputs of length `2^n`, any output it returns satisfies the NTRU equation. |

Unfrozen helpers: `add`, `sub`, `smul`, `mulX`, `const` (list arithmetic), `normList`,
`embedList`, `conjList`, `baseSolveList`.

### 5. The link to VCVio (`VCVio.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `ntruEq_of_checkNtru_ofInt8` | theorem | Same soundness, for the exact data type VCVio outputs (arrays of `Int8`, modulus 12289). Accepted outputs of VCVio's `solve_NTRU` are proved correct. Note: this is per output (Level A), not "VCVio is correct" (Level B). |

Unfrozen helpers: `ofInt8` (Int8 array → integer list), `falconModulus` (= 12289).

### 6. Mitaka (`Mitaka.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `ntruEq_of_keyGenCore_eq_some` | theorem | Mitaka's key-generation completion step (which reuses Falcon's solver) is correct. |
| `ntruEq_of_keyGenCoreList_eq_some` | theorem | The same, for the executable list version. |

Unfrozen helpers: `MitakaParams`, `keyGenCore`, `keyGenCoreList`.

### 7. Toward shortness (`SizeBound.lean`)

| Name | Kind | In plain English |
|---|---|---|
| `GramSchmidtIdentity` | def | The algebraic identity behind Babai reduction: if `μ` is the exact (rational) projection coefficient, then `(F − μf, G − μg)` equals `q / (f·f* + g·g*)` times `(−g*, f*)`. Here `*` is the adjoint `X ↦ X⁻¹`. |
| `gramSchmidtIdentity` | theorem | **Proved**: that identity holds. |
| `BabaiSizeBound` | def | **Stated, not proved**: if `k` rounds `μ` to within ½ in every coefficient, the reduced pair `(F − kf, G − kg)` is at most the exact-projection length plus `(2^n / 2) · ‖(f, g)‖`. This is the shortness goal; approving it approves the *target* we would then try to prove. |

Unfrozen helpers: `K n` (ℚ[X]/(X^(2^n)+1)), `toK`, `l2Pair` (Euclidean length of a pair),
`lInf` (largest coefficient), `IsAdjoint`.

### Things worth a second look

- **`solve` takes `red` as an arbitrary function.** That is deliberate: it makes correctness
  independent of how rounding is done. It also means these theorems say nothing about
  shortness; that is only `BabaiSizeBound`'s job.
- **`isSome_falconSolve_iff` is about the abstract solver**, not VCVio's code. Transferring it
  is Level C.
- **`BabaiSizeBound` uses the coefficient norm**, not the FFT/canonical-embedding norm that
  Falcon's security analysis uses. They differ by a constant factor. Tell me if you want the
  other one.
- **`ntruEq_of_checkNtru_ofInt8`** covers only outputs that pass the check. It does not
  claim VCVio never outputs a wrong answer.

## Task 2 — the gate

`audit.py` checks four things, and any violation is exit 1:

1. **Frozen hashes.** Each declaration in `frozen/statements.json` has a sha256 of its statement text. Comments are stripped and whitespace is normalised. For a theorem the text runs up to `:=`; for a def or structure it is the whole block. The file's earlier `variable` commands are included.
2. **`sorry` and `admit`.** Scanned in `FnDsaVerif/`, `FnDsaVerif.lean` and `test/`, and also looked for in the build log.
3. **Axioms.** `#print axioms` runs on every frozen theorem and every name in `scripts/Axioms.lean`.
4. **Forbidden tokens.** `native_decide` is allowed only through `frozen/allow_native_decide.txt`, which is empty. Also banned: `axiom`, `implemented_by`, `@[extern` and `debug.skipKernelTC`.

There are 28 frozen statements:

- **7 marked approved:** `NtruEq`, `TowerLevel`, `solve`, `reduce_preserves`, `base_case`, `lift_preserves` and `solve_correct`, all from your `NTRUSolve.lean`.
- **21 of mine,** hashed but `approved_by: null`. The audit warns on these until you approve them. They include the definitions the statements depend on (`toR`, `mul`, `checkNtru`, `φ`, `R`, `N`, …), because weakening a definition weakens every statement that uses it.

To re-freeze after a deliberate change: `python -I scripts/audit.py --freeze NAME`.

Gate test (`bash scripts/test_gate.sh`, output in `logs/gate_*.out`):

| Case | Planted change | Build | `check.sh` | Auditor said |
|---|---|---|---|---|
| A | `theorem gate_tmp_sorry : (1 : Nat) = 2 := sorry` in `Mitaka.lean` | passes (warning) | exit 1 | `SORRY` (source) + `SORRY (build log)` |
| B | `vcvio_output_sound` gets `(hgate : logn ≤ 3)`, a real weakening | **passes** | exit 1 | `FROZEN STATEMENT CHANGED … expected 9eaa9ffd839e got 44cba2ec4241` |

Case B is the important one. The weakened theorem still proves and nothing downstream breaks, so only the hash catches it.

An auditor bug was found and fixed while building this. Lean writes ``declaration uses `sorry` `` with backticks, and the first version of the build-log check looked for quotes. It would never have fired.

## Task 3 — draft statements (for your review)

**Scope:**

- Layer 1 targets VCVio's `BigInt31.lean`, the `zint_*` operations on 31-bit limbs.
- Layer 3 targets `SmallPrimeNTT.lean`, the `mp_*` operations over the RNS primes.
- **Not** VCVio's `NTT.lean`. That one works mod 12289, signing uses it, and it already proves `ntt_negacyclicMul`. `solve_NTRU` never calls it, so it doesn't help Level B.

The models are defined in the file and need reviewing along with the statements:

| Model | Meaning |
|---|---|
| `limbVal a off stride len` | Σ getLimb·2^(31i) |
| `LimbsOK` | every limb is a 31-bit word |
| `limbSigned` | two's complement on 31·len bits |
| `Touched` | the write positions, used for frame conditions |
| `GoodPrime p p0i` | p is prime, (4/3)·2^30 < p < 2^31, and p·p0i ≡ −1 (mod 2^32) |
| `GoodNTTPrime` | adds R2 = 2^64 mod p, and that g has order 2048 with ig = g⁻¹ (both in Montgomery form) |
| `nttPoint` | γ^(2·brv(i)+1) |
| `negaMulCoeff` | coefficient of the product mod X^n + 1 |

**Layer 1a: word arithmetic mod p**

| Statement | Claim (all inputs < p, `GoodPrime`) |
|---|---|
| `bi_mp_add_spec`, `bi_mp_sub_spec` | result < p and ≡ a ± b |
| `bi_mp_half_spec` | result < p and 2·result ≡ a |
| `bi_mp_mmul_spec`, `sp_mp_montymul_spec` | result < p and result·2^32 ≡ a·b |

**Layer 1b: big integers**

| Statement | Claim |
|---|---|
| `zint_add_spec` | val r + c·2^(31len) = val a + val b, c ≤ 1, limbs OK, size kept, nothing past len changes |
| `zint_sub_spec` | val r − c·2^(31len) = val a − val b (in ℤ), c ≤ 1, same frame |
| `zint_mul_small_spec` | val r + c·2^(31len) = val m · x for x < 2^31, c < 2^31 |
| `zint_add_mul_small_spec` | strided: val over len+1 limbs = val x + val y · s; positions outside `Touched` unchanged |
| `zint_mod_small_unsigned_spec` | result = val d mod p (read-only, so no bounds hypothesis needed) |
| `zint_negate_spec` | ctl ∈ {0, 0xFFFFFFFF}: keep, or (2^(31len) − val) mod 2^(31len) |
| `zint_norm_zero_spec` | for val x < val m: signed result = x − m if m < 2x, else x |

**Layer 3: NTT**

| Statement | Claim |
|---|---|
| `PRIMES_good` | all 308 table entries satisfy `GoodNTTPrime` |
| `mp_set_spec` | \|v\| < p lands in [0, p) with the right residue |
| `mp_norm_spec` | gives the centred representative, \|·\| < p/2 |
| `mp_mkgmigm_fst` | the forward twiddles of `mp_mkgmigm` equal `mp_mkgm` |
| `mp_NTT_eval` | entry i = Σ_j a_j · nttPoint(i)^j, output canonical (plain domain: the Montgomery factors of the twiddles cancel) |
| `mp_iNTT_mp_NTT` | iNTT ∘ NTT = id, as array equality |
| `mp_NTT_mul` | pointwise `montymul(montymul(â,b̂),R2)` then iNTT = negacyclic product mod p, the exact pattern at `NTRUSolver.lean` 186–190; this is what layers 4–5 consume |

**Decisions to review before freezing:**

- Frames are stated as `r[i]? = a[i]?` outside the written positions. Some callers rely on these frames; `zint_rebuild_CRT` writes interleaved strided integers into a single array.
- `zint_add_mul_small` overwrites limb `len` with the carry, so its old content is ignored. The statement reflects this.
- `PRIMES_good` must be proved without `native_decide`, since its allow-list is empty. The route is `norm_num` primality on 308 primes below 2^31, which may be slow. If you would rather allow-list one `native_decide`, decide that now, before freezing.
- In the NTT statements `logn ≤ 10`, matching the 1024-entry `REV10` table.

**Counterexample finder** (`drafts/LevelBCheck.lean`, output in `logs/levelB_check.out`):

- It runs VCVio's own executable code against Nat models of each statement.
- Inputs: random values, all-ones limbs and boundary values (m/2, m/2+1, m−1), across all 308 primes.

| Statements | Pass / total |
|---|---|
| 7 word ops | 3000/3000 each |
| `zint_add`, `zint_sub`, `zint_mul_small`, `zint_add_mul_small`, `zint_mod_small_unsigned`, `zint_negate` | 3000/3000 each |
| `zint_norm_zero` (len > 0 only) | 2569/2569 |
| `PRIMES_good` | 308/308 |
| `mp_NTT_eval` (n ≤ 128) | 86/86 |
| `mp_iNTT_mp_NTT` (n = 1…1024) | 92/92 |
| `mp_NTT_mul` (n ≤ 256) | 88/88 |
| `mp_mkgmigm_fst` | 92/92 |

No statement looked false. This is evidence, not proof.

**Note for layer 5,** recorded as asked: `reduce_preserves` holds for **any** multiplier k. So however k is rounded (float or fixed point), the equation cannot break; rounding only affects shortness. Layer 5 therefore needs no numerical statement for Level B.

## Mathlib-style rewrite (after task 3)

Requested: rewrite the whole library to Mathlib's standards. Done; **no statement changed
meaning**, but every statement's text did, so all 28 frozen statements were re-hashed with
`approved_by: null` — including the 7 from your original `NTRUSolve.lean`, which you had
approved by the freeze rule. They need your review again (the map below is for that).

What "Mathlib standard" means here:

* **Linters on:** `lakefile.toml` sets `weak.linter.mathlibStandardSet = true` and
  `autoImplicit = false` (Mathlib's recommendation for downstream projects). The build has
  0 lint warnings. Batteries' environment linters (`lake exe runLinter`, which Mathlib CI runs:
  docBlame, simpNF, unusedArguments, …) pass on all 8 modules.
* **File layout:** copyright header, imports, then a `/-! # Title … ## Main definitions …
  ## Main statements … ## References -/` module docstring; docstrings on definitions and main
  theorems; lines ≤ 100 characters.
* **Naming:** types and `Prop`s in UpperCamelCase, data in lowerCamelCase, theorems in
  snake_case named after their statement (`ntruEq_of_solve_eq_some`, `isSome_falconSolve_iff`),
  dot notation on `NtruEq` (`h.reduce k`, `h.lift L`); no single-letter Greek identifiers.
* **Proof style:** no `;` chains, `next … =>` instead of `rename_i`, `fun x ↦`, `variable`
  sections.
* **Not adopted:** the new module system (`module` / `public import`). Mathlib v4.37.0 itself
  uses it, hence the build's "designed for use with the module system" notices; switching
  needs `@[expose]` decisions for every definition and is a separate change.

Re-run after the rewrite (all identical to before):

* `check.sh`: status 0; audit 28 frozen, 26 axiom checks, 0 violations; T4 80/80 and
  ALL OK against the sympy reference; VCVio 67/67.
* Planted bugs (`scripts/mutants/run.sh`, `logs/mutants.out`): all 5 rejected by the proofs;
  executable side M1 80/81, M2 33/34, M3 80/81, M4 81/81 outputs fail, M5 caught only with
  nonzero `k` (0/81 → 81/81), control 0/81. **This re-verifies the "5/5" metric.**
* Benchmark regenerated from the new sources: 60/60 tasks and solutions verify
  (`logs/benchmark_verify.out`); `benchmark/README.md` is now generated from `index.json`.
* Gate test (`scripts/test_gate.sh`): both planted violations still fail `check.sh`.

### Name map (old → new)

| File | Old | New |
|---|---|---|
| `NTRUSolve.lean` → `NtruSolve.lean` | `TowerLevel` fields `ι σ N hN` | `embed conj norm embed_norm` |
| | `reduce_preserves k h` | `NtruEq.reduce h k` (argument order: `h` first) |
| | `base_case` | `NtruEq.of_bezout` |
| | `lift_preserves L h` | `NtruEq.lift L h` |
| | `solve_correct` | `ntruEq_of_solve_eq_some` |
| `Tower.lean` | `φ`, `R`, `x` | `towerPoly`, `TowerRing`, `gen` |
| | `ι`, `σ`, `ιA`, `σA`, `N` | `embed`, `conj`, `embedAlgHom`, `conjAlgHom`, `fieldNorm` |
| | `hN`, `N_mk`, `level` | `embed_fieldNorm`, `fieldNorm_mk`, `towerLevel` |
| | `ev`, `od`, `decomp`, `ev_decomp`, `od_decomp` | `evenPart`, `oddPart`, `eq_expand_evenPart_add`, `evenPart_expand_add`, `oddPart_expand_add` |
| | `x_pow`, `expand_φ`, `σ_ι`, `σ_σ`, `mk_decomp`, `ι_mk_normPoly` | `gen_pow_two_pow`, `expand_towerPoly`, `conj_embed`, `conj_conj`, `mk_eq_embed_add`, `embed_mk_normPoly` |
| | `R0Equiv`, `x_zero` | `towerRingZeroEquiv`, `gen_zero` |
| `Concrete.lean` → `Solver.lean` | `normDown` | `iterNorm` |
| | `baseSolver_correct`, `baseSolver_isSome_iff` | `ntruEq_of_baseSolver_eq_some`, `isSome_baseSolver_iff` |
| | `falconSolve_correct`, `falconSolve_isSome_iff`, `falconSolve_exists`, `solve_isSome_iff` | `ntruEq_of_falconSolve_eq_some`, `isSome_falconSolve_iff`, `exists_falconSolve_eq_some`, `isSome_solve_iff` |
| `Coeffs.lean` | `toR`, `checkNtru_sound` | `toTowerRing`, `ntruEq_of_checkNtru` |
| `Exec.lean` → `SolveList.lean` | `normL`, `iotaL`, `sigmaL`, `baseL`, `solveL`, `P` | `normList`, `embedList`, `conjList`, `baseSolveList`, `solveList`, `toPoly` |
| | `solveL_correct` | `ntruEq_of_solveList_eq_some` |
| `VCVioLink.lean` → `VCVio.lean` | `q`, `vcvio_output_sound` | `falconModulus`, `ntruEq_of_checkNtru_ofInt8` |
| `Mitaka.lean` | `mitakaKeyGenCore(_correct, _isSome_iff)`, `…L…` | `keyGenCore`, `ntruEq_of_keyGenCore_eq_some`, `isSome_keyGenCore_iff`, `keyGenCoreList`, `ntruEq_of_keyGenCoreList_eq_some`; field `α` → `qualityBound` |
| `SizeBound.lean` | `φQ`, `pb`, `l2pair`, `linf`, `gramSchmidtIdentity_holds` | `towerPolyRat`, `coeffBasis`, `l2Pair`, `lInf`, `gramSchmidtIdentity` |

`NOTES.md` and `REPORT_overnight.md` are history and still use the old names.

**Auditor change in this step:** the `variable` context in a statement hash now respects
`section`/`namespace … end` scoping (before, a `variable` from a closed section leaked into
later hashes; harmless but inaccurate).

## Log stats

`logs/pipeline_attempts.jsonl` (schema v2, one line per attempt, retries included):

- 10 attempts: 7 succeeded, 3 failed.
- By role: auditor 5, spec-writer 2, counterexample-finder 1, infra 1, ci 1.
- Failures:
  - Auditor statement extraction cut `TowerLevel` short at the blank lines left by stripped docstrings (`other`).
  - The build-log regex looked for quotes instead of backticks (`other`).
  - The draft elaboration timed out after 900 s (`timeout`). `PRIMES[i]` without an explicit bound proof made Lean expand the 308-entry literal; fixed with `PRIMES[i]'h`, after which it elaborates in 30 s.
- Wall time was measured for 4 attempts (1102 s). **Tokens were not measured** (all null): the session has no token counter, and I did not estimate.
- The old `logs/attempts.jsonl` (65 lines, old schema) is kept unchanged and is not merged.

## Environment notes

- Commits `058044e` and `5f3ece7` carry a "Claude Opus 5.6" co-author line. The session model is Opus 5.5, and later commits use that.
- A VS Code window is still running a Lean v4.27.0 server on the deleted `GlimpseOfLean-Cheenta` folder. It uses 9 workers and about 10 GB of RAM, and it slowed every job this session. Close it.
