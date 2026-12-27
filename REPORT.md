# Morning report — FnDsaVerif, night of 2026-12-27/28

Everything below was checked by `bash scripts/check.sh` (exit 0): `lake build`, no
`sorry`/`admit`/`axiom`/`native_decide` in `FnDsaVerif/` or `test/`, `#print axioms` on all
main theorems, the T4 tests, the Python cross-check and the VCVio-output certification.
Full output: `logs/check.out`. 8 commits, one per task.

## Headline
- **The field-norm law is proved for the real Falcon tower.** `Tower.hN :
  ι (N f) = f * σ f` on `R k = ℤ[X]/(X^(2^k)+1)`, giving `Tower.level : TowerLevel (R k) (R (k+1))`.
  `NtruEq`, `TowerLevel`, and the statements of `solve_correct`/`lift_preserves` are untouched.
- **Concrete NTRUSolve correctness (T3):** `falconSolve_correct` (every output satisfies
  `f*G − g*F = q` in `ℤ[X]/(X^(2^n)+1)`) and `falconSolve_isSome_iff` (it succeeds iff
  `gcd(N…N f, N…N g) = 1`).
- **Link to VCVio's `NTRUSolver.lean`:** a verified executable checker (`checkNtru_sound`)
  certified **67/67** outputs of VCVio's real `solve_NTRU` (n = 4 … 1024). VCVio itself
  proves nothing about NTRUSolve, so this is the first machine-checked statement about
  those outputs. What is *not* proved: that VCVio's code refines `solve`.
- Bonus: an executable solver `solveL` that is **proved** correct (`solveL_correct`), not
  just tested.

## Tasks
| Task | Status | Where |
|---|---|---|
| T0 setup, cache, `scripts/check.sh` | done | `e3bbd94` |
| T1 VCVio survey | done — VCVio has no norm law and no NTRU-solver theorem; T2 not skipped | NOTES.md "VCVio status" |
| T2 concrete tower + `hN` + `R 0 ≃ ℤ` | done | `FnDsaVerif/Tower.lean`, `e592b94` |
| T3 concrete corollary | done | `FnDsaVerif/Concrete.lean`, `3c9045c` |
| Link `solve_correct` ↔ VCVio NTRUSolver | done (proof bridge + execution; refinement proof open) | `Coeffs.lean`, `VCVioLink.lean`, `vcvio_link/`, `test/VCVioOutputs.lean` |
| T4 executable check + Python ref | done, 80/80, sympy identical outputs; also *proved* (`solveL_correct`) | `Exec.lean`, `test/ExecTests.lean`, `scripts/ntru_ref.py` |
| T5 planted bugs | done, 5/5 caught by proof; 4/5 by k = 0 tests, 5/5 after the fix below | NOTES.md "T5", `scripts/mutants/` |
| T6 benchmark | done, 60 tasks, 60/60 verified | `benchmark/` |
| T7 size bound + Mitaka | done: bound stated (Gram–Schmidt identity proved), Mitaka reuses everything | `SizeBound.lean`, `Mitaka.lean`, NOTES.md "T7" |

Nothing was blocked; no proposals for changing the frozen definitions.

## Main theorems and their axioms
All show only `propext`, `Classical.choice`, `Quot.sound` (`reduce_preserves` only uses
`propext`, `Quot.sound`).

```
FnDsa.solve_correct                       [propext, Classical.choice, Quot.sound]
FnDsa.Tower.hN                            [propext, Classical.choice, Quot.sound]
FnDsa.Tower.N_mk                          [propext, Classical.choice, Quot.sound]
FnDsa.Tower.level                         [propext, Classical.choice, Quot.sound]
FnDsa.Tower.R0Equiv                       [propext, Classical.choice, Quot.sound]
FnDsa.Tower.σ_ι / σ_σ                     [propext, Classical.choice, Quot.sound]
FnDsa.Tower.baseSolver_correct            [propext, Classical.choice, Quot.sound]
FnDsa.Tower.baseSolver_isSome_iff         [propext, Classical.choice, Quot.sound]
FnDsa.Tower.falconSolve_correct           [propext, Classical.choice, Quot.sound]
FnDsa.Tower.falconSolve_isSome_iff        [propext, Classical.choice, Quot.sound]
FnDsa.Tower.falconSolve_exists            [propext, Classical.choice, Quot.sound]
FnDsa.Coeffs.toR_mul                      [propext, Classical.choice, Quot.sound]
FnDsa.Coeffs.checkNtru_sound              [propext, Classical.choice, Quot.sound]
FnDsa.Coeffs.toR_normL / iotaL / sigmaL   [propext, Classical.choice, Quot.sound]
FnDsa.Coeffs.solveL_correct               [propext, Classical.choice, Quot.sound]
FnDsa.VCVioLink.vcvio_output_sound        [propext, Classical.choice, Quot.sound]
FnDsa.Mitaka.mitakaKeyGenCore_correct     [propext, Classical.choice, Quot.sound]
FnDsa.Mitaka.mitakaKeyGenCore_isSome_iff  [propext, Classical.choice, Quot.sound]
FnDsa.Mitaka.mitakaKeyGenCoreL_correct    [propext, Classical.choice, Quot.sound]
FnDsa.SizeBound.gramSchmidtIdentity_holds [propext, Classical.choice, Quot.sound]
```
`Classical.choice` comes from Mathlib's `AdjoinRoot`/`Polynomial` (noncomputable), and from
`Tower.rep` (a chosen representative). `N_mk` shows `N` does not depend on that choice.

## Numbers (`logs/attempts.jsonl`)
- Lemma attempts logged: **63**; succeeded: **55** distinct lemmas; failed attempts: **8**
  (5 tactic-failure, 2 bad-plan, 1 missing-lemma). Every failed *lemma* was later proved.
  The 4 failures that are not lemmas were the VCVio harness, big literals, and two
  SizeBound definitions, all fixed.
- Reuse: **34/55 (62%)** of proved lemmas reuse a Mathlib or project lemma; **24/55 (44%)**
  reuse Mathlib directly (27 distinct Mathlib lemmas, e.g. `AdjoinRoot.liftAlgHom`,
  `algHom_ext`, `mk_eq_mk`, `Polynomial.coeff_expand`, `coeff_contract`, `expand_aeval`,
  `Int.gcd_eq_gcd_ab`); 11/55 reuse earlier project lemmas.
- Caveat: the log was written per task from the session record, not by an automatic hook on
  every tactic run, so small fix-and-retry loops inside one lemma count as one attempt.
- Benchmark: 60 tasks (21 easy, 17 medium, 22 hard).
- Planted bugs: 5/5 caught.

## Findings worth a human look
1. **T4 as originally written would not catch "k applied only to F"** (M5): with k = 0,
   `F − 0·f = F`. The tests now also run a nonzero scalar reduction. The proof catches it
   regardless, because `solve_correct` holds for every `red`.
2. **Iterated norm = resultant**: on all 80 test cases, `N…N f` equals sympy's
   `Res(f, X^n+1)`. This matches VCVio's comment that `make_fg_deepest` computes
   resultants. It is checked by tests, not proved.
3. The VCVio harness's sampler is coarse at logn = 9 (σ ≈ 2.8 instead of 4.05), and VCVio's
   solver rejected all 40 samples there (its `|F|,|G| ≤ 127` guard). That is a harness
   limitation, not a solver bug.

## Open questions
1. **Refinement proof VCVio → `solve`.** Do you want it? It needs a spec for VCVio's
   `BigInt31`/RNS/CRT layer plus its NTT laws, probably in VCVio itself. Suggested first
   lemma: `make_fg_step` computes `normL` modulo each small prime.
2. **Toolchain.** VCVio is on v4.37.0, this project on v4.38.0-rc2. Should this project pin
   to VCVio's toolchain and Mathlib so the link can become a direct `import`?
3. **`BabaiSizeBound`**: prove it next (plan in NOTES.md), or first sharpen it to Falcon's
   exact bound (needs `ℚ[X]/(X^(2^n)+1)` as a field, i.e. cyclotomic irreducibility)?
4. **Benchmark leakage policy.** Tasks include all *earlier* lemmas with proofs. Should
   tasks hide earlier proofs (statements only), to make the benchmark harder?
5. Mitaka's non-power-of-two parameter sets need a different tower. Are they in scope?

## Environment notes
- All builds are on F:. Project `.lake` → `F:\FnDsaVerif-build\.lake` (junction), Mathlib cache
  `F:\mathlib-cache` (user env var `MATHLIB_CACHE_DIR`), VCVio build → `F:\VCV-io-build`.
- The project's footprint on C: is about 60 MB (sources plus the 56 MB VCVio source clone).
