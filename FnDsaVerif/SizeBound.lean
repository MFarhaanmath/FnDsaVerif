/-
  T7 (stretch). The Babai size-reduction bound — STATED, NOT PROVED.

  Correctness of NTRUSolve never depends on the reduction multiplier `k` (see
  `reduce_preserves`, `solve_correct`). Its *size* does. Over `K = ℚ[X]/(X^(2^n)+1)`, with
  the adjoint `a* (X) = a(X⁻¹)` and `D = f f* + g g*`, the real Babai multiplier is
  `μ = (F f* + G g*) / D`, and Falcon takes `k ≈ ⌊μ⌉` coefficientwise. Then

      (F - k f, G - k g) = (F - μ f, G - μ g) + (μ - k)·(f, g),

  where the first summand is the Gram–Schmidt part, equal to `q·(-g*, f*)/D` by the NTRU
  equation (`GramSchmidtIdentity`), and the second is small when `‖μ - k‖∞ ≤ 1/2`
  (`BabaiSizeBound`). Both are only `Prop`s here; proof plan in NOTES.md (T7).
-/
import FnDsaVerif.Tower
import Mathlib.RingTheory.PowerBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FnDsa.SizeBound

open Polynomial FnDsa.Tower

/-- `X^(2^n) + 1` over `ℚ`. -/
noncomputable def φQ (n : ℕ) : ℚ[X] := X ^ (2 ^ n) + 1

theorem φQ_monic (n : ℕ) : (φQ n).Monic := by
  unfold φQ
  exact monic_X_pow_add (by
    rw [degree_one]; exact_mod_cast Nat.pos_of_ne_zero (by positivity))

theorem aeval_φQ {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (y : A) :
    aeval y (φQ n) = y ^ (2 ^ n) + 1 := by
  simp [φQ]

theorem rootQ_pow (n : ℕ) : AdjoinRoot.root (φQ n) ^ (2 ^ n) + 1 = 0 := by
  rw [← aeval_φQ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- `K n = ℚ[X]/(X^(2^n)+1)`. -/
abbrev K (n : ℕ) : Type := AdjoinRoot (φQ n)

/-- The coefficient basis `1, X, …, X^(2^n - 1)` of `K n`. -/
noncomputable def pb (n : ℕ) := AdjoinRoot.powerBasis' (φQ_monic n)

/-- Coefficient `i` of `a`. -/
noncomputable def coeffK {n : ℕ} (a : K n) (i : Fin (pb n).dim) : ℚ := (pb n).basis.repr a i

/-- Euclidean norm of the coefficient vector of a pair `(a, b)`. -/
noncomputable def l2pair {n : ℕ} (a b : K n) : ℝ :=
  Real.sqrt (∑ i, ((coeffK a i : ℝ) ^ 2 + (coeffK b i : ℝ) ^ 2))

/-- Max-norm of the coefficient vector. -/
noncomputable def linf {n : ℕ} (a : K n) : ℝ :=
  ((Finset.univ.sup fun i => ‖(coeffK a i : ℝ)‖₊ : NNReal) : ℝ)

/-- `R n → K n`, induced by `ℤ → ℚ`. -/
noncomputable def toK (n : ℕ) : R n →+* K n :=
  AdjoinRoot.lift (algebraMap ℤ (K n)) (AdjoinRoot.root (φQ n)) (by
    simp only [φ, eval₂_add, eval₂_X_pow, eval₂_one]
    exact rootQ_pow n)

/-- The adjoint `a ↦ a*`, `X ↦ X⁻¹ = -X^(2^n - 1)`, given as an arbitrary map with its
defining property (it is a ring hom; constructing it is part of the proof plan). -/
def IsAdjoint {n : ℕ} (adj : K n → K n) : Prop :=
  (∀ a b, adj (a * b) = adj a * adj b) ∧ (∀ a b, adj (a + b) = adj a + adj b) ∧
    (∀ c : ℚ, adj (algebraMap ℚ _ c) = algebraMap ℚ _ c) ∧
    adj (AdjoinRoot.root _) * AdjoinRoot.root _ = 1

/-- **Gram–Schmidt identity** (statement). If `f G - g F = q` and `μ D = F f* + G g*`, then
`(F - μ f) D = -q g*` and `(G - μ g) D = q f*`. -/
def GramSchmidtIdentity : Prop :=
  ∀ (n : ℕ) (adj : K n → K n), IsAdjoint adj →
    ∀ (q : ℤ) (f g F G : R n) (μ : K n), NtruEq q f g F G →
      let D := toK n f * adj (toK n f) + toK n g * adj (toK n g)
      μ * D = toK n F * adj (toK n f) + toK n G * adj (toK n g) →
        (toK n F - μ * toK n f) * D = -(q : K n) * adj (toK n g) ∧
        (toK n G - μ * toK n g) * D = (q : K n) * adj (toK n f)

/-- The Gram–Schmidt identity holds (pure algebra; only `BabaiSizeBound` is left open). -/
theorem gramSchmidtIdentity_holds : GramSchmidtIdentity := by
  intro n adj _ q f g F G μ h D hμ
  have hK := congrArg (toK n) h
  simp only [map_sub, map_mul, map_intCast] at hK
  constructor
  · linear_combination (-(adj (toK n g))) * hK - toK n f * hμ
  · linear_combination (adj (toK n f)) * hK - toK n g * hμ

/-- **Babai size bound** (statement). If `μ` is the exact Babai coefficient and the integer
multiplier `k` rounds it (`‖μ - k‖∞ ≤ 1/2`), the reduced pair is at most the Gram–Schmidt
part plus `(2^n / 2)·‖(f, g)‖`. -/
def BabaiSizeBound : Prop :=
  ∀ (n : ℕ) (adj : K n → K n), IsAdjoint adj →
    ∀ (q : ℤ) (f g F G k : R n) (μ : K n), NtruEq q f g F G →
      μ * (toK n f * adj (toK n f) + toK n g * adj (toK n g)) =
          toK n F * adj (toK n f) + toK n G * adj (toK n g) →
      linf (μ - toK n k) ≤ 1 / 2 →
        l2pair (toK n (F - k * f)) (toK n (G - k * g)) ≤
          l2pair (toK n F - μ * toK n f) (toK n G - μ * toK n g) +
            (2 ^ n / 2 : ℝ) * l2pair (toK n f) (toK n g)

end FnDsa.SizeBound
