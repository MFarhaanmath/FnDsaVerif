/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.SolveList
import FnDsaVerif.Solver

/-!
# Mitaka key generation reuses Falcon's NTRUSolve

Mitaka changes Falcon in three places: the distribution of the short pair `(f, g)` (the key
generation input), a quality test on `(f, g)` (a bound `α` on the Gram–Schmidt norm) and the
signing sampler. The completion `(F, G)` with `f * G - g * F = q` is the same NTRUSolve on
the same tower `ℤ[X]/(X ^ 2 ^ k + 1)`, so its correctness is exactly
`FnDsa.Tower.ntruEq_of_falconSolve_eq_some`; nothing here is re-proved.

## Main definitions

* `FnDsa.Mitaka.MitakaParams`: the parameters relevant to key generation.
* `FnDsa.Mitaka.keyGenCore`: the deterministic core of key generation.
* `FnDsa.Mitaka.keyGenCoreList`: its executable counterpart.

## Main statements

* `FnDsa.Mitaka.ntruEq_of_keyGenCore_eq_some`, `FnDsa.Mitaka.isSome_keyGenCore_iff`,
  `FnDsa.Mitaka.ntruEq_of_keyGenCoreList_eq_some`.

## Implementation notes

Only the power-of-two parameter sets are covered. Mitaka's intermediate parameter sets use
non-power-of-two cyclotomics and need a different tower. Sampling and the quality test are
out of scope.

## References

* T. Espitau, P.-A. Fouque, F. Gérard, M. Rossi, A. Takahashi, M. Tibouchi, A. Wallet, Y. Yu,
  *Mitaka: A Simpler, Parallelizable, Maskable Variant of Falcon*, Eurocrypt 2022.
-/

namespace FnDsa.Mitaka

open FnDsa.Tower

/-- Mitaka parameters relevant to key generation (the sampler is abstracted away). -/
structure MitakaParams where
  /-- The base-2 logarithm of the ring degree. -/
  logn : ℕ
  /-- The modulus (`12289` in the power-of-two parameter sets). -/
  q : ℤ
  /-- The quality bound `α` on the Gram–Schmidt norm of the basis. -/
  qualityBound : ℚ

/-- The deterministic core of Mitaka key generation: given `(f, g)` that passed the quality
test, complete them with Falcon's NTRUSolve (any reduction multipliers). -/
noncomputable def keyGenCore (P : MitakaParams)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (f g : TowerRing P.logn) : Option (TowerRing P.logn × TowerRing P.logn) :=
  falconSolve P.q red P.logn f g

/-- Mitaka's completion is correct: this is `ntruEq_of_falconSolve_eq_some`. -/
theorem ntruEq_of_keyGenCore_eq_some (P : MitakaParams)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (f g F G : TowerRing P.logn) (h : keyGenCore P red f g = some (F, G)) :
    f * G - g * F = (P.q : TowerRing P.logn) :=
  ntruEq_of_falconSolve_eq_some P.q red P.logn f g F G h

/-- Mitaka's completion succeeds exactly when the resultants are coprime: this is
`isSome_falconSolve_iff`. -/
theorem isSome_keyGenCore_iff (P : MitakaParams)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (f g : TowerRing P.logn) :
    (keyGenCore P red f g).isSome ↔ Int.gcd (bottom P.logn f) (bottom P.logn g) = 1 :=
  isSome_falconSolve_iff P.q red P.logn f g

/-- The executable Mitaka completion: the same proved executable solver. -/
def keyGenCoreList (logn : ℕ) (q : ℤ) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ)
    (f g : List ℤ) : Option (List ℤ × List ℤ) :=
  Coeffs.solveList q red logn f g

/-- The executable Mitaka completion is correct: this is `ntruEq_of_solveList_eq_some`. -/
theorem ntruEq_of_keyGenCoreList_eq_some (logn : ℕ) (q : ℤ)
    (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) (f g F G : List ℤ)
    (hf : f.length = 2 ^ logn) (hg : g.length = 2 ^ logn)
    (h : keyGenCoreList logn q red f g = some (F, G)) :
    NtruEq q (Coeffs.toTowerRing logn f) (Coeffs.toTowerRing logn g)
      (Coeffs.toTowerRing logn F) (Coeffs.toTowerRing logn G) :=
  Coeffs.ntruEq_of_solveList_eq_some q red logn f g F G hf hg h

end FnDsa.Mitaka
