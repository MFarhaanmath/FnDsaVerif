/-
  The concrete Falcon tower  R k = ℤ[X]/(X^(2^k)+1).

  * `ι k : R k →+* R (k+1)` is induced by X ↦ X²,
  * `σ k : R (k+1) →+* R (k+1)` is induced by X ↦ -X,
  * `N k : R (k+1) → R k` is the field norm: writing f(X) = a(X²) + X·b(X²),
    `N f = a² - X·b²`.

  Main results:
  * `hN : ι (N f) = f * σ f`, hence `level k : TowerLevel (R k) (R (k+1))`;
  * `N_mk` : `N` is well defined, i.e. `N (mk p) = mk (ev p ^ 2 - X * od p ^ 2)` for
    *every* representative `p` (so `N` really is the even/odd-part formula);
  * `R0Equiv : R 0 ≃ₐ[ℤ] ℤ`, the base of the tower (X ↦ -1).
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import FnDsaVerif.NTRUSolve

namespace FnDsa.Tower

open Polynomial

/-! ### The rings -/

/-- The defining polynomial `X^(2^k) + 1` of level `k`. -/
noncomputable def φ (k : ℕ) : ℤ[X] := X ^ (2 ^ k) + 1

/-- Level `k` of the tower: `ℤ[X]/(X^(2^k)+1)`. -/
abbrev R (k : ℕ) : Type := AdjoinRoot (φ k)

/-- The generator `X` of level `k`. -/
noncomputable abbrev x (k : ℕ) : R k := AdjoinRoot.root (φ k)

theorem x_pow (k : ℕ) : x k ^ (2 ^ k) = -1 := by
  have h := AdjoinRoot.mk_self (f := φ k)
  simp only [φ, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem expand_φ (k : ℕ) : expand ℤ 2 (φ k) = φ (k + 1) := by
  simp only [φ, map_add, map_pow, expand_X, map_one, ← pow_mul, ← pow_succ']

/-! ### The embedding `ι` (X ↦ X²) and the conjugation `σ` (X ↦ -X) -/

/-- `ι` as a `ℤ`-algebra map. -/
noncomputable def ιA (k : ℕ) : R k →ₐ[ℤ] R (k + 1) :=
  AdjoinRoot.liftAlgHom (φ k) (Algebra.ofId ℤ _) (x (k + 1) ^ 2) (by
    simp only [φ, eval₂_add, eval₂_X_pow, eval₂_one, ← pow_mul, ← pow_succ', x_pow,
      neg_add_cancel])

/-- `σ` as a `ℤ`-algebra map. Well defined because `2^(k+1)` is even, so
`(-X)^(2^(k+1)) + 1 = X^(2^(k+1)) + 1`. -/
noncomputable def σA (k : ℕ) : R (k + 1) →ₐ[ℤ] R (k + 1) :=
  AdjoinRoot.liftAlgHom (φ (k + 1)) (Algebra.ofId ℤ _) (-x (k + 1)) (by
    simp only [φ, eval₂_add, eval₂_X_pow, eval₂_one]
    rw [Even.neg_pow (Nat.even_pow.mpr ⟨even_two, k.succ_ne_zero⟩), x_pow, neg_add_cancel])

/-- The embedding `R k → R (k+1)`, `X ↦ X²`. -/
noncomputable def ι (k : ℕ) : R k →+* R (k + 1) := (ιA k).toRingHom

/-- The conjugation of `R (k+1)` over `R k`, `X ↦ -X`. -/
noncomputable def σ (k : ℕ) : R (k + 1) →+* R (k + 1) := (σA k).toRingHom

theorem ιA_x (k : ℕ) : ιA k (x k) = x (k + 1) ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem σA_x (k : ℕ) : σA k (x (k + 1)) = -x (k + 1) := AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem ι_apply (k : ℕ) (y : R k) : ι k y = ιA k y := rfl

@[simp] theorem σ_apply (k : ℕ) (y : R (k + 1)) : σ k y = σA k y := rfl

@[simp] theorem ι_x (k : ℕ) : ι k (x k) = x (k + 1) ^ 2 := ιA_x k

@[simp] theorem σ_x (k : ℕ) : σ k (x (k + 1)) = -x (k + 1) := σA_x k

/-- `σ` fixes the image of `ι`. -/
theorem σ_ι (k : ℕ) (y : R k) : σ k (ι k y) = ι k y := by
  have h : (σA k).comp (ιA k) = ιA k :=
    AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, ιA_x, map_pow, σA_x, neg_sq])
  exact DFunLike.congr_fun h y

/-- `σ` is an involution. -/
theorem σ_σ (k : ℕ) (y : R (k + 1)) : σ k (σ k y) = y := by
  have h : (σA k).comp (σA k) = AlgHom.id ℤ _ :=
    AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, σA_x, map_neg, σA_x, neg_neg]; rfl)
  exact DFunLike.congr_fun h y

/-! ### Even / odd parts of an integer polynomial -/

/-- Even part: `ev p` is `a` in `p(X) = a(X²) + X·b(X²)`. -/
noncomputable def ev (p : ℤ[X]) : ℤ[X] := contract 2 p

/-- Odd part: `od p` is `b` in `p(X) = a(X²) + X·b(X²)`. -/
noncomputable def od (p : ℤ[X]) : ℤ[X] := contract 2 p.divX

/-- Every polynomial splits as `p(X) = a(X²) + X·b(X²)`. -/
theorem decomp (p : ℤ[X]) : p = expand ℤ 2 (ev p) + X * expand ℤ 2 (od p) := by
  ext n
  rcases n with _ | n
  · simp [ev, coeff_expand two_pos, coeff_contract two_ne_zero]
  · rw [coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos, ev, od,
      coeff_contract two_ne_zero, coeff_contract two_ne_zero, coeff_divX]
    split_ifs with h1 h2 h2
    · omega
    · rw [Nat.div_mul_cancel h1, add_zero]
    · rw [Nat.div_mul_cancel h2, zero_add]
    · omega

/-- The splitting is unique: the even part of `a(X²) + X·b(X²)` is `a`. -/
theorem ev_decomp (a b : ℤ[X]) : ev (expand ℤ 2 a + X * expand ℤ 2 b) = a := by
  ext n
  rw [ev, coeff_contract two_ne_zero, coeff_add, coeff_expand two_pos,
    if_pos (dvd_mul_left 2 n), Nat.mul_div_cancel n two_pos]
  rcases n with _ | n
  · simp
  · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos,
      if_neg (by omega), add_zero]

/-- The splitting is unique: the odd part of `a(X²) + X·b(X²)` is `b`. -/
theorem od_decomp (a b : ℤ[X]) : od (expand ℤ 2 a + X * expand ℤ 2 b) = b := by
  ext n
  rw [od, coeff_contract two_ne_zero, coeff_divX, coeff_add, coeff_X_mul,
    coeff_expand two_pos, coeff_expand two_pos, if_neg (by omega),
    if_pos (dvd_mul_left 2 n), Nat.mul_div_cancel n two_pos, zero_add]

/-- The norm formula on polynomials: `a² - X·b²`. -/
noncomputable def normPoly (p : ℤ[X]) : ℤ[X] := ev p ^ 2 - X * od p ^ 2

/-! ### The field norm on the quotient -/

theorem mk_expand (k : ℕ) (a : ℤ[X]) :
    AdjoinRoot.mk (φ (k + 1)) (expand ℤ 2 a) = ι k (AdjoinRoot.mk (φ k) a) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, expand_aeval, ι_apply,
    ← Polynomial.aeval_algHom_apply, ιA_x]

/-- In `R (k+1)`, `mk p = ι a + X · ι b`. -/
theorem mk_decomp (k : ℕ) (p : ℤ[X]) :
    AdjoinRoot.mk (φ (k + 1)) p =
      ι k (AdjoinRoot.mk (φ k) (ev p)) + x (k + 1) * ι k (AdjoinRoot.mk (φ k) (od p)) := by
  conv_lhs => rw [decomp p]
  rw [map_add, map_mul, AdjoinRoot.mk_X, mk_expand, mk_expand]

/-- The norm identity for an arbitrary representative. -/
theorem ι_mk_normPoly (k : ℕ) (p : ℤ[X]) :
    ι k (AdjoinRoot.mk (φ k) (normPoly p)) =
      AdjoinRoot.mk (φ (k + 1)) p * σ k (AdjoinRoot.mk (φ (k + 1)) p) := by
  rw [mk_decomp, map_add, map_mul, σ_ι, σ_ι, σ_x, normPoly, map_sub, map_pow, map_mul,
    map_pow, AdjoinRoot.mk_X, map_sub, map_pow, map_mul, map_pow, ι_x]
  ring

/-- A chosen representative of an element of `R k`. -/
noncomputable def rep (k : ℕ) (f : R k) : ℤ[X] := (AdjoinRoot.mk_surjective f).choose

theorem mk_rep (k : ℕ) (f : R k) : AdjoinRoot.mk (φ k) (rep k f) = f :=
  (AdjoinRoot.mk_surjective f).choose_spec

/-- The field norm `N : R (k+1) → R k`: `N f = a² - X·b²` where `f = a(X²) + X·b(X²)`. -/
noncomputable def N (k : ℕ) (f : R (k + 1)) : R k := AdjoinRoot.mk (φ k) (normPoly (rep (k + 1) f))

/-- **The field-norm law** `ι (N f) = f * σ f`. -/
theorem hN (k : ℕ) (f : R (k + 1)) : ι k (N k f) = f * σ k f := by
  rw [N, ι_mk_normPoly, mk_rep]

/-- `N` does not depend on the chosen representative: it is `a² - X·b²` for *any* `p`
with `f = mk p`. -/
theorem N_mk (k : ℕ) (p : ℤ[X]) :
    N k (AdjoinRoot.mk (φ (k + 1)) p) = AdjoinRoot.mk (φ k) (normPoly p) := by
  set p' := rep (k + 1) (AdjoinRoot.mk (φ (k + 1)) p)
  obtain ⟨h, hh⟩ : φ (k + 1) ∣ p' - p := AdjoinRoot.mk_eq_mk.mp (mk_rep _ _)
  have hp' : p' = expand ℤ 2 (ev p + φ k * ev h) + X * expand ℤ 2 (od p + φ k * od h) := by
    have e1 := decomp p
    have e2 := decomp h
    rw [map_add, map_add, map_mul, map_mul, expand_φ]
    linear_combination hh + e1 + φ (k + 1) * e2
  have hev : ev p' = ev p + φ k * ev h := by rw [hp', ev_decomp]
  have hod : od p' = od p + φ k * od h := by rw [hp', od_decomp]
  rw [N, normPoly, normPoly, hev, hod]
  simp only [map_sub, map_pow, map_mul, map_add, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- **Falcon's tower, level `k → k+1`.** -/
noncomputable def level (k : ℕ) : TowerLevel (R k) (R (k + 1)) where
  ι := ι k
  σ := σ k
  N := N k
  hN := hN k

/-! ### The base of the tower: `ℤ[X]/(X+1) ≅ ℤ` -/

/-- Evaluation at `X = -1`. -/
noncomputable def evalNegOne : R 0 →ₐ[ℤ] ℤ :=
  AdjoinRoot.liftAlgHom (φ 0) (Algebra.ofId ℤ ℤ) (-1) (by simp [φ])

theorem x_zero : x 0 = -1 := by simpa using x_pow 0

/-- `R 0 = ℤ[X]/(X+1) ≅ ℤ`, via `X ↦ -1`. -/
noncomputable def R0Equiv : R 0 ≃ₐ[ℤ] ℤ :=
  AlgEquiv.ofAlgHom evalNegOne (Algebra.ofId ℤ (R 0))
    (AlgHom.ext fun z => by simp)
    (AdjoinRoot.algHom_ext (by
      simp [evalNegOne, AdjoinRoot.liftAlgHom_root, x_zero.symm]))

theorem R0Equiv_x : R0Equiv (x 0) = -1 := by
  simp [R0Equiv, evalNegOne, AdjoinRoot.liftAlgHom_root]

end FnDsa.Tower
