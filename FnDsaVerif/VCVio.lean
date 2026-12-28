/-
  Link between `solve_correct` and VCVio's `LatticeCrypto/Falcon/Concrete/NTRUSolver.lean`.

  VCVio (toolchain v4.37.0, its own Mathlib pin) cannot be imported here (v4.38.0-rc2), and
  its solver is an executable port of c-fn-dsa (RNS + NTT on `UInt32` limbs) with no
  correctness theorem. The link therefore has two proved ends and one executable middle:

  | VCVio (executable)                 | this project (proved)                                |
  |------------------------------------|------------------------------------------------------|
  | `make_fg_step` : N(f)(x²)=f(x)f(-x) | `Tower.N`, law `Tower.hN`; list form `toR_normL`     |
  | `make_fg_deepest` (resultants)     | `Tower.normDown` / `Tower.bottom` (= Res(f, xⁿ+1),   |
  |                                    |   cross-checked with sympy, `scripts/ntru_ref.py`)   |
  | `solve_NTRU_deepest` (zint_bezout, | `Tower.baseSolver`, `baseSolver_correct`             |
  |   scale by q)                      |   (`base_case` in `NTRUSolve.lean`)                  |
  | `solve_NTRU_intermediate`, `_depth0`| one step of `solve`: `lift_preserves` (ι F'·σ g,     |
  |   (lift + Babai `poly_sub_scaled`)  |   ι G'·σ f) then `reduce_preserves` (any k)          |
  | `solve_NTRU` output `(F, G)`       | `falconSolve_correct` / `solveL_correct`             |
  | `Scheme.ntruEquation`              | `NtruEq q` in `Tower.R n`; decided by `checkNtru`    |

  `vcvio_output_sound` below states the bridge at VCVio's I/O type (`Array Int8`): any
  output that our checker accepts satisfies the NTRU equation in `ℤ[X]/(X^(2^logn)+1)`.
  `test/VCVioOutputs.lean` runs the checker on real VCVio outputs (`logs/vcvio_outputs.jsonl`).

  What is NOT proved: that VCVio's code refines `solve` (that would need a refinement proof
  of the RNS/NTT big-integer arithmetic). See NOTES.md, "VCVio status".
-/
import FnDsaVerif.Coeffs

namespace FnDsa.VCVioLink

open FnDsa.Coeffs

/-- The Falcon modulus. -/
def q : ℤ := 12289

/-- VCVio's coefficient arrays, as integer coefficient lists. -/
def ofInt8 (a : Array Int8) : List ℤ := a.toList.map Int8.toInt

/-- **The bridge.** If our verified checker accepts an output `(F, G)` of VCVio's
`solve_NTRU logn f g`, then `f * G - g * F = q` in `ℤ[X]/(X^(2^logn)+1)`. -/
theorem vcvio_output_sound (logn : ℕ) (f g F G : Array Int8)
    (h : checkNtru logn q (ofInt8 f) (ofInt8 g) (ofInt8 F) (ofInt8 G) = true) :
    NtruEq q (toR logn (ofInt8 f)) (toR logn (ofInt8 g)) (toR logn (ofInt8 F))
      (toR logn (ofInt8 G)) :=
  checkNtru_sound logn q _ _ _ _ h

end FnDsa.VCVioLink
