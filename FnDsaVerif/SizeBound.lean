/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerBasis
import FnDsaVerif.Tower

/-!
# The Babai size-reduction bound (statement)

The correctness of NTRUSolve does not depend on the size-reduction multiplier `k`
(`FnDsa.NtruEq.reduce`); the size of its output does. Over `K n = ℚ[X]/(X ^ 2 ^ n + 1)`,
with the adjoint `a ↦ a*` (`X ↦ X⁻¹`) and `D = f f* + g g*`, the exact Babai coefficient is
`μ = (F f* + G g*) / D`, and Falcon takes `k ≈ ⌊μ⌉` coefficientwise. Then
`(F - k f, G - k g) = (F - μ f, G - μ g) + (μ - k) (f, g)`. The first summand is the
Gram–Schmidt part, equal to `q (-g*, f*) / D` by the NTRU equation; the second is small
when `‖μ - k‖∞ ≤ 1 / 2`.

## Main definitions

* `FnDsa.SizeBound.K n`: the ring `ℚ[X]/(X ^ 2 ^ n + 1)`.
* `FnDsa.SizeBound.toK n : TowerRing n →+* K n`.
* `FnDsa.SizeBound.GramSchmidtIdentity`, `FnDsa.SizeBound.BabaiSizeBound`: the two
  statements, as `Prop`s.

## Main statements

* `FnDsa.SizeBound.gramSchmidtIdentity`: the Gram–Schmidt identity holds.

## Implementation notes

`BabaiSizeBound` is stated, not proved. The adjoint is taken as any map with the
properties in `IsAdjoint`; constructing it is part of the proof plan in `NOTES.md`.
-/

namespace FnDsa.SizeBound

open Polynomial FnDsa.Tower

/-- The polynomial `X ^ 2 ^ n + 1` over `ℚ`. -/
noncomputable def towerPolyRat (n : ℕ) : ℚ[X] := X ^ 2 ^ n + 1

theorem towerPolyRat_monic (n : ℕ) : (towerPolyRat n).Monic := by
  unfold towerPolyRat
  exact monic_X_pow_add (by
    rw [degree_one]
    exact_mod_cast Nat.pos_of_ne_zero (by positivity))

theorem aeval_towerPolyRat {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (y : A) :
    aeval y (towerPolyRat n) = y ^ 2 ^ n + 1 := by
  simp [towerPolyRat]

theorem root_pow_two_pow_add_one (n : ℕ) :
    AdjoinRoot.root (towerPolyRat n) ^ 2 ^ n + 1 = 0 := by
  rw [← aeval_towerPolyRat, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- The ring `K n = ℚ[X]/(X ^ 2 ^ n + 1)`. -/
abbrev K (n : ℕ) : Type := AdjoinRoot (towerPolyRat n)

/-- The coefficient basis `1, X, …, X ^ (2 ^ n - 1)` of `K n`. -/
noncomputable def coeffBasis (n : ℕ) : PowerBasis ℚ (K n) :=
  AdjoinRoot.powerBasis' (towerPolyRat_monic n)

/-- Coefficient `i` of `a`. -/
noncomputable def coeffK {n : ℕ} (a : K n) (i : Fin (coeffBasis n).dim) : ℚ :=
  (coeffBasis n).basis.repr a i

/-- The Euclidean norm of the coefficient vector of a pair `(a, b)`. -/
noncomputable def l2Pair {n : ℕ} (a b : K n) : ℝ :=
  Real.sqrt (∑ i, ((coeffK a i : ℝ) ^ 2 + (coeffK b i : ℝ) ^ 2))

/-- The max-norm of the coefficient vector. -/
noncomputable def lInf {n : ℕ} (a : K n) : ℝ :=
  ((Finset.univ.sup fun i ↦ ‖(coeffK a i : ℝ)‖₊ : NNReal) : ℝ)

/-- The map `TowerRing n → K n` induced by `ℤ → ℚ`. -/
noncomputable def toK (n : ℕ) : TowerRing n →+* K n :=
  AdjoinRoot.lift (algebraMap ℤ (K n)) (AdjoinRoot.root (towerPolyRat n)) (by
    simp only [towerPoly, eval₂_add, eval₂_X_pow, eval₂_one]
    exact root_pow_two_pow_add_one n)

/-- `adj` is the adjoint `a ↦ a*`, given by `X ↦ X⁻¹ = -X ^ (2 ^ n - 1)`. -/
def IsAdjoint {n : ℕ} (adj : K n → K n) : Prop :=
  (∀ a b, adj (a * b) = adj a * adj b) ∧ (∀ a b, adj (a + b) = adj a + adj b) ∧
    (∀ c : ℚ, adj (algebraMap ℚ _ c) = algebraMap ℚ _ c) ∧
    adj (AdjoinRoot.root _) * AdjoinRoot.root _ = 1

/-- **The Gram–Schmidt identity** (statement). If `f G - g F = q` and
`μ D = F f* + G g*`, then `(F - μ f) D = -q g*` and `(G - μ g) D = q f*`. -/
def GramSchmidtIdentity : Prop :=
  ∀ (n : ℕ) (adj : K n → K n), IsAdjoint adj →
    ∀ (q : ℤ) (f g F G : TowerRing n) (μ : K n), NtruEq q f g F G →
      let D := toK n f * adj (toK n f) + toK n g * adj (toK n g)
      μ * D = toK n F * adj (toK n f) + toK n G * adj (toK n g) →
        (toK n F - μ * toK n f) * D = -(q : K n) * adj (toK n g) ∧
        (toK n G - μ * toK n g) * D = (q : K n) * adj (toK n f)

/-- The Gram–Schmidt identity holds. -/
theorem gramSchmidtIdentity : GramSchmidtIdentity := by
  intro n adj _ q f g F G μ h D hμ
  have hK := congrArg (toK n) h
  simp only [map_sub, map_mul, map_intCast] at hK
  constructor
  · linear_combination (-(adj (toK n g))) * hK - toK n f * hμ
  · linear_combination (adj (toK n f)) * hK - toK n g * hμ

/-- **The Babai size bound** (statement). If `μ` is the exact Babai coefficient and the
multiplier `k` rounds it (`‖μ - k‖∞ ≤ 1 / 2`), the reduced pair is at most the Gram–Schmidt
part plus `(2 ^ n / 2) * ‖(f, g)‖`. -/
def BabaiSizeBound : Prop :=
  ∀ (n : ℕ) (adj : K n → K n), IsAdjoint adj →
    ∀ (q : ℤ) (f g F G k : TowerRing n) (μ : K n), NtruEq q f g F G →
      μ * (toK n f * adj (toK n f) + toK n g * adj (toK n g)) =
          toK n F * adj (toK n f) + toK n G * adj (toK n g) →
      lInf (μ - toK n k) ≤ 1 / 2 →
        l2Pair (toK n (F - k * f)) (toK n (G - k * g)) ≤
          l2Pair (toK n F - μ * toK n f) (toK n G - μ * toK n g) +
            (2 ^ n / 2 : ℝ) * l2Pair (toK n f) (toK n g)

end FnDsa.SizeBound
