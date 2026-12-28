/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.AdjoinRoot
import FnDsaVerif.NtruSolve

/-!
# The Falcon tower `ℤ[X]/(X ^ 2 ^ k + 1)`

This file builds the concrete tower of rings used by Falcon's NTRUSolve and shows that each
step is a `FnDsa.TowerLevel`.

## Main definitions

* `FnDsa.Tower.towerPoly k`: the polynomial `X ^ 2 ^ k + 1`.
* `FnDsa.Tower.TowerRing k`: the ring `ℤ[X]/(X ^ 2 ^ k + 1)`, with generator `gen k`.
* `FnDsa.Tower.embed k : TowerRing k →+* TowerRing (k + 1)`, induced by `X ↦ X ^ 2`.
* `FnDsa.Tower.conj k : TowerRing (k + 1) →+* TowerRing (k + 1)`, induced by `X ↦ -X`.
* `FnDsa.Tower.fieldNorm k : TowerRing (k + 1) → TowerRing k`: writing
  `f(X) = a(X ^ 2) + X * b(X ^ 2)`, `fieldNorm k f = a ^ 2 - X * b ^ 2`.
* `FnDsa.Tower.towerLevel k`: the `FnDsa.TowerLevel` with these maps.
* `FnDsa.Tower.towerRingZeroEquiv : TowerRing 0 ≃ₐ[ℤ] ℤ`, the base of the tower (`X ↦ -1`).

## Main statements

* `FnDsa.Tower.embed_fieldNorm`: the norm law `embed (fieldNorm f) = f * conj f`.
* `FnDsa.Tower.fieldNorm_mk`: the norm is the even/odd formula for *every* representative,
  not only for the one chosen to define it.

## Implementation notes

`fieldNorm` is defined through a chosen representative (`rep`), which makes the norm law
immediate; `fieldNorm_mk` then shows that the choice does not matter.
-/

namespace FnDsa.Tower

open Polynomial

/-! ### The rings -/

/-- The defining polynomial `X ^ 2 ^ k + 1` of level `k`. -/
noncomputable def towerPoly (k : ℕ) : ℤ[X] := X ^ 2 ^ k + 1

/-- Level `k` of the tower: `ℤ[X]/(X ^ 2 ^ k + 1)`. -/
abbrev TowerRing (k : ℕ) : Type := AdjoinRoot (towerPoly k)

/-- The generator `X` of level `k`. -/
noncomputable abbrev gen (k : ℕ) : TowerRing k := AdjoinRoot.root (towerPoly k)

theorem gen_pow_two_pow (k : ℕ) : gen k ^ 2 ^ k = -1 := by
  have h := AdjoinRoot.mk_self (f := towerPoly k)
  simp only [towerPoly] at h
  exact eq_neg_of_add_eq_zero_left h

theorem expand_towerPoly (k : ℕ) : expand ℤ 2 (towerPoly k) = towerPoly (k + 1) := by
  simp only [towerPoly, map_add, map_pow, expand_X, map_one, ← pow_mul, ← pow_succ']

/-! ### The embedding (`X ↦ X ^ 2`) and the conjugation (`X ↦ -X`) -/

/-- The embedding `TowerRing k → TowerRing (k + 1)`, `X ↦ X ^ 2`, as a `ℤ`-algebra map. -/
noncomputable def embedAlgHom (k : ℕ) : TowerRing k →ₐ[ℤ] TowerRing (k + 1) :=
  AdjoinRoot.liftAlgHom (towerPoly k) (Algebra.ofId ℤ _) (gen (k + 1) ^ 2) (by
    simp only [towerPoly, eval₂_add, eval₂_X_pow, eval₂_one, ← pow_mul, ← pow_succ',
      gen_pow_two_pow, neg_add_cancel])

/-- The conjugation `X ↦ -X` of `TowerRing (k + 1)`, as a `ℤ`-algebra map. It is well
defined because `2 ^ (k + 1)` is even, so `(-X) ^ 2 ^ (k + 1) + 1 = X ^ 2 ^ (k + 1) + 1`. -/
noncomputable def conjAlgHom (k : ℕ) : TowerRing (k + 1) →ₐ[ℤ] TowerRing (k + 1) :=
  AdjoinRoot.liftAlgHom (towerPoly (k + 1)) (Algebra.ofId ℤ _) (-gen (k + 1)) (by
    simp only [towerPoly, eval₂_add, eval₂_X_pow, eval₂_one]
    rw [Even.neg_pow (Nat.even_pow.mpr ⟨even_two, k.succ_ne_zero⟩), gen_pow_two_pow,
      neg_add_cancel])

/-- The embedding `TowerRing k →+* TowerRing (k + 1)`, `X ↦ X ^ 2`. -/
noncomputable def embed (k : ℕ) : TowerRing k →+* TowerRing (k + 1) := (embedAlgHom k).toRingHom

/-- The conjugation of `TowerRing (k + 1)` over `TowerRing k`, `X ↦ -X`. -/
noncomputable def conj (k : ℕ) : TowerRing (k + 1) →+* TowerRing (k + 1) :=
  (conjAlgHom k).toRingHom

theorem embedAlgHom_gen (k : ℕ) : embedAlgHom k (gen k) = gen (k + 1) ^ 2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem conjAlgHom_gen (k : ℕ) : conjAlgHom k (gen (k + 1)) = -gen (k + 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp]
theorem embed_apply (k : ℕ) (y : TowerRing k) : embed k y = embedAlgHom k y := rfl

@[simp]
theorem conj_apply (k : ℕ) (y : TowerRing (k + 1)) : conj k y = conjAlgHom k y := rfl

theorem embed_gen (k : ℕ) : embed k (gen k) = gen (k + 1) ^ 2 := embedAlgHom_gen k

theorem conj_gen (k : ℕ) : conj k (gen (k + 1)) = -gen (k + 1) := conjAlgHom_gen k

/-- The conjugation fixes the image of the embedding. -/
theorem conj_embed (k : ℕ) (y : TowerRing k) : conj k (embed k y) = embed k y := by
  have h : (conjAlgHom k).comp (embedAlgHom k) = embedAlgHom k :=
    AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, embedAlgHom_gen, map_pow, conjAlgHom_gen, neg_sq])
  exact DFunLike.congr_fun h y

/-- The conjugation is an involution. -/
theorem conj_conj (k : ℕ) (y : TowerRing (k + 1)) : conj k (conj k y) = y := by
  have h : (conjAlgHom k).comp (conjAlgHom k) = AlgHom.id ℤ _ :=
    AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, conjAlgHom_gen, map_neg, conjAlgHom_gen, neg_neg]
      rfl)
  exact DFunLike.congr_fun h y

/-! ### Even and odd parts of an integer polynomial -/

/-- The even part: `evenPart p = a` where `p(X) = a(X ^ 2) + X * b(X ^ 2)`. -/
noncomputable def evenPart (p : ℤ[X]) : ℤ[X] := contract 2 p

/-- The odd part: `oddPart p = b` where `p(X) = a(X ^ 2) + X * b(X ^ 2)`. -/
noncomputable def oddPart (p : ℤ[X]) : ℤ[X] := contract 2 p.divX

/-- Every polynomial splits as `p(X) = a(X ^ 2) + X * b(X ^ 2)`. -/
theorem eq_expand_evenPart_add (p : ℤ[X]) :
    p = expand ℤ 2 (evenPart p) + X * expand ℤ 2 (oddPart p) := by
  ext n
  rcases n with _ | n
  · simp [evenPart, coeff_expand two_pos, coeff_contract two_ne_zero]
  · rw [coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos, evenPart, oddPart,
      coeff_contract two_ne_zero, coeff_contract two_ne_zero, coeff_divX]
    split_ifs with h1 h2 h2
    · omega
    · rw [Nat.div_mul_cancel h1, add_zero]
    · rw [Nat.div_mul_cancel h2, zero_add]
    · omega

/-- The splitting is unique: the even part of `a(X ^ 2) + X * b(X ^ 2)` is `a`. -/
theorem evenPart_expand_add (a b : ℤ[X]) :
    evenPart (expand ℤ 2 a + X * expand ℤ 2 b) = a := by
  ext n
  rw [evenPart, coeff_contract two_ne_zero, coeff_add, coeff_expand two_pos,
    ite_eq_left (dvd_mul_left 2 n), Nat.mul_div_cancel n two_pos]
  rcases n with _ | n
  · simp
  · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos,
      ite_eq_right (by omega), add_zero]

/-- The splitting is unique: the odd part of `a(X ^ 2) + X * b(X ^ 2)` is `b`. -/
theorem oddPart_expand_add (a b : ℤ[X]) :
    oddPart (expand ℤ 2 a + X * expand ℤ 2 b) = b := by
  ext n
  rw [oddPart, coeff_contract two_ne_zero, coeff_divX, coeff_add, coeff_X_mul,
    coeff_expand two_pos, coeff_expand two_pos, ite_eq_right (by omega),
    ite_eq_left (dvd_mul_left 2 n), Nat.mul_div_cancel n two_pos, zero_add]

/-- The norm formula on polynomials: `a ^ 2 - X * b ^ 2`. -/
noncomputable def normPoly (p : ℤ[X]) : ℤ[X] := evenPart p ^ 2 - X * oddPart p ^ 2

/-! ### The field norm on the quotient -/

theorem mk_expand (k : ℕ) (a : ℤ[X]) :
    AdjoinRoot.mk (towerPoly (k + 1)) (expand ℤ 2 a) = embed k (AdjoinRoot.mk (towerPoly k) a) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, expand_aeval, embed_apply,
    ← Polynomial.aeval_algHom_apply, embedAlgHom_gen]

/-- In `TowerRing (k + 1)`, `mk p = embed a + X * embed b`. -/
theorem mk_eq_embed_add (k : ℕ) (p : ℤ[X]) :
    AdjoinRoot.mk (towerPoly (k + 1)) p =
      embed k (AdjoinRoot.mk (towerPoly k) (evenPart p)) +
        gen (k + 1) * embed k (AdjoinRoot.mk (towerPoly k) (oddPart p)) := by
  conv_lhs => rw [eq_expand_evenPart_add p]
  rw [map_add, map_mul, AdjoinRoot.mk_X, mk_expand, mk_expand]

/-- The norm law for an arbitrary representative. -/
theorem embed_mk_normPoly (k : ℕ) (p : ℤ[X]) :
    embed k (AdjoinRoot.mk (towerPoly k) (normPoly p)) =
      AdjoinRoot.mk (towerPoly (k + 1)) p * conj k (AdjoinRoot.mk (towerPoly (k + 1)) p) := by
  rw [mk_eq_embed_add, map_add, map_mul, conj_embed, conj_embed, conj_gen, normPoly, map_sub,
    map_pow, map_mul, map_pow, AdjoinRoot.mk_X, map_sub, map_pow, map_mul, map_pow, embed_gen]
  ring

/-- A chosen representative of an element of `TowerRing k`. -/
noncomputable def rep (k : ℕ) (f : TowerRing k) : ℤ[X] := (AdjoinRoot.mk_surjective f).choose

theorem mk_rep (k : ℕ) (f : TowerRing k) : AdjoinRoot.mk (towerPoly k) (rep k f) = f :=
  (AdjoinRoot.mk_surjective f).choose_spec

/-- The field norm `TowerRing (k + 1) → TowerRing k`: `fieldNorm k f = a ^ 2 - X * b ^ 2`
where `f = a(X ^ 2) + X * b(X ^ 2)`. -/
noncomputable def fieldNorm (k : ℕ) (f : TowerRing (k + 1)) : TowerRing k :=
  AdjoinRoot.mk (towerPoly k) (normPoly (rep (k + 1) f))

/-- **The field-norm law** `embed (fieldNorm f) = f * conj f`. -/
theorem embed_fieldNorm (k : ℕ) (f : TowerRing (k + 1)) :
    embed k (fieldNorm k f) = f * conj k f := by
  rw [fieldNorm, embed_mk_normPoly, mk_rep]

/-- The field norm does not depend on the chosen representative: it is `a ^ 2 - X * b ^ 2`
for *any* `p` with `f = mk p`. -/
theorem fieldNorm_mk (k : ℕ) (p : ℤ[X]) :
    fieldNorm k (AdjoinRoot.mk (towerPoly (k + 1)) p) =
      AdjoinRoot.mk (towerPoly k) (normPoly p) := by
  set p' := rep (k + 1) (AdjoinRoot.mk (towerPoly (k + 1)) p)
  obtain ⟨h, hh⟩ : towerPoly (k + 1) ∣ p' - p := AdjoinRoot.mk_eq_mk.mp (mk_rep _ _)
  have hp' : p' = expand ℤ 2 (evenPart p + towerPoly k * evenPart h) +
      X * expand ℤ 2 (oddPart p + towerPoly k * oddPart h) := by
    have e1 := eq_expand_evenPart_add p
    have e2 := eq_expand_evenPart_add h
    rw [map_add, map_add, map_mul, map_mul, expand_towerPoly]
    linear_combination hh + e1 + towerPoly (k + 1) * e2
  have hev : evenPart p' = evenPart p + towerPoly k * evenPart h := by
    rw [hp', evenPart_expand_add]
  have hod : oddPart p' = oddPart p + towerPoly k * oddPart h := by
    rw [hp', oddPart_expand_add]
  rw [fieldNorm, normPoly, normPoly, hev, hod]
  simp only [map_sub, map_pow, map_mul, map_add, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- **Falcon's tower, level `k → k + 1`.** -/
noncomputable def towerLevel (k : ℕ) : TowerLevel (TowerRing k) (TowerRing (k + 1)) where
  embed := embed k
  conj := conj k
  norm := fieldNorm k
  embed_norm := embed_fieldNorm k

/-! ### The base of the tower: `ℤ[X]/(X + 1) ≃ ℤ` -/

/-- Evaluation at `X = -1`. -/
noncomputable def evalNegOne : TowerRing 0 →ₐ[ℤ] ℤ :=
  AdjoinRoot.liftAlgHom (towerPoly 0) (Algebra.ofId ℤ ℤ) (-1) (by simp [towerPoly])

theorem gen_zero : gen 0 = -1 := by simpa using gen_pow_two_pow 0

/-- `TowerRing 0 = ℤ[X]/(X + 1) ≃ ℤ`, via `X ↦ -1`. -/
noncomputable def towerRingZeroEquiv : TowerRing 0 ≃ₐ[ℤ] ℤ :=
  AlgEquiv.ofAlgHom evalNegOne (Algebra.ofId ℤ (TowerRing 0))
    (AlgHom.ext fun z ↦ by simp)
    (AdjoinRoot.algHom_ext (by
      simp [evalNegOne, AdjoinRoot.liftAlgHom_root, gen_zero.symm]))

theorem towerRingZeroEquiv_gen : towerRingZeroEquiv (gen 0) = -1 := by
  simp [towerRingZeroEquiv, evalNegOne, AdjoinRoot.liftAlgHom_root]

end FnDsa.Tower
