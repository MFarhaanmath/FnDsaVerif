/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.Coeffs

/-!
# Bridge to VCVio's executable NTRU solver

VCVio (`Verified-zkEVM/VCV-io`, `LatticeCrypto/Falcon/Concrete/NTRUSolver.lean`) ports
c-fn-dsa's NTRU solver (RNS and NTT arithmetic on `UInt32` limbs); it has no correctness
theorem. It is read-only here and not a dependency of this library. This file states the
bridge at VCVio's input/output type `Array Int8`: an output accepted by the verified checker
`FnDsa.Coeffs.checkNtru` satisfies the NTRU equation.

The stages of VCVio's solver correspond to the proved objects of this library as follows.

| VCVio (executable)                         | this library (proved)                          |
|--------------------------------------------|------------------------------------------------|
| `make_fg_step`: `N(f)(X ^ 2) = f(X) f(-X)` | `Tower.fieldNorm`, `Tower.embed_fieldNorm`     |
| `make_fg_deepest` (resultants)             | `Tower.iterNorm`, `Tower.bottom`               |
| `solve_NTRU_deepest` (`zint_bezout`)       | `Tower.baseSolver`, `NtruEq.of_bezout`         |
| `solve_NTRU_intermediate`, `_depth0`       | one step of `solve`: `NtruEq.lift`, then       |
|                                            | `NtruEq.reduce` (any multiplier)               |
| `solve_NTRU` output `(F, G)`               | `Tower.ntruEq_of_falconSolve_eq_some`          |
| `Scheme.ntruEquation`                      | `NtruEq q` in `TowerRing n`, decided by        |
|                                            | `Coeffs.checkNtru`                             |

## Main statements

* `FnDsa.VCVio.ntruEq_of_checkNtru_ofInt8`: if the checker accepts `(F, G)`, then
  `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ logn + 1)`.

## Implementation notes

This is a per-output guarantee. That VCVio's solver refines `FnDsa.solve` is not proved; the
draft statements for that proof are in `drafts/LevelB.lean`.
-/

namespace FnDsa.VCVio

open FnDsa.Coeffs

/-- The Falcon modulus `q = 12289`. -/
def falconModulus : ℤ := 12289

/-- VCVio's coefficient arrays, as integer coefficient lists. -/
def ofInt8 (a : Array Int8) : List ℤ := a.toList.map Int8.toInt

/-- **The bridge.** If the verified checker accepts an output `(F, G)` of VCVio's
`solve_NTRU logn f g`, then `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ logn + 1)`. -/
theorem ntruEq_of_checkNtru_ofInt8 (logn : ℕ) (f g F G : Array Int8)
    (h : checkNtru logn falconModulus (ofInt8 f) (ofInt8 g) (ofInt8 F) (ofInt8 G) = true) :
    NtruEq falconModulus (toTowerRing logn (ofInt8 f)) (toTowerRing logn (ofInt8 g))
      (toTowerRing logn (ofInt8 F)) (toTowerRing logn (ofInt8 G)) :=
  ntruEq_of_checkNtru logn falconModulus _ _ _ _ h

end FnDsa.VCVio
