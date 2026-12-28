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
