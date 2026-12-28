/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.Tower

/-!
# NTRUSolve on the Falcon tower

This file instantiates the abstract solver `FnDsa.solve` with Falcon's tower
`TowerRing k = ℤ[X]/(X ^ 2 ^ k + 1)` and an extended-gcd base solver.

## Main definitions

* `FnDsa.Tower.iterNorm n : TowerRing n → TowerRing 0`: the iterated field norm.
* `FnDsa.Tower.bottom n f : ℤ`: the integer `iterNorm n f`, through `TowerRing 0 ≃ ℤ`.
* `FnDsa.Tower.baseSolver q`: the extended-gcd solver at level `0`.
* `FnDsa.Tower.falconSolve q red n`: NTRUSolve on `TowerRing n`.

## Main statements

* `FnDsa.Tower.ntruEq_of_falconSolve_eq_some`: every output `(F, G)` satisfies
  `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ n + 1)`, for all reduction multipliers.
* `FnDsa.Tower.isSome_falconSolve_iff`: the solver succeeds if and only if
  `gcd (bottom n f) (bottom n g) = 1`.
* `FnDsa.Tower.exists_falconSolve_eq_some`: under that condition a solution is returned.
-/

namespace FnDsa.Tower

/-- The iterated field norm `TowerRing n → TowerRing 0`. -/
noncomputable def iterNorm : (n : ℕ) → TowerRing n → TowerRing 0
  | 0, f => f
  | n + 1, f => iterNorm n (fieldNorm n f)

/-- The integer at the bottom of the tower: `iterNorm n f`, read in `ℤ`. -/
noncomputable def bottom (n : ℕ) (f : TowerRing n) : ℤ := towerRingZeroEquiv (iterNorm n f)

/-- The base solver over `TowerRing 0 ≃ ℤ`: if `gcd a b = 1`, with Bézout coefficients
`u = Int.gcdA a b`, `v = Int.gcdB a b`, return `(F, G) = (-q * v, q * u)`. -/
noncomputable def baseSolver (q : ℤ) (f g : TowerRing 0) : Option (TowerRing 0 × TowerRing 0) :=
  if Int.gcd (towerRingZeroEquiv f) (towerRingZeroEquiv g) = 1 then
    some (((-q * Int.gcdB (towerRingZeroEquiv f) (towerRingZeroEquiv g) : ℤ) : TowerRing 0),
      ((q * Int.gcdA (towerRingZeroEquiv f) (towerRingZeroEquiv g) : ℤ) : TowerRing 0))
  else none

/-- The base solver succeeds exactly when the gcd is `1`. -/
theorem isSome_baseSolver_iff (q : ℤ) (f g : TowerRing 0) :
    (baseSolver q f g).isSome ↔ Int.gcd (towerRingZeroEquiv f) (towerRingZeroEquiv g) = 1 := by
  unfold baseSolver
  split_ifs with h <;> simp [h]

/-- The base solver is correct. -/
theorem ntruEq_of_baseSolver_eq_some (q : ℤ) :
    ∀ f g F G, baseSolver q f g = some (F, G) → NtruEq q f g F G := by
  intro f g F G h
  unfold baseSolver at h
  split_ifs at h with hg
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold NtruEq
  apply towerRingZeroEquiv.injective
  have hb := Int.gcd_eq_gcd_ab (towerRingZeroEquiv f) (towerRingZeroEquiv g)
  rw [hg] at hb
  simp only [map_sub, map_mul, map_intCast, Int.cast_id]
  push_cast at hb
  linear_combination (-q) * hb

/-- Falcon's NTRUSolve on `TowerRing n`, with arbitrary size-reduction multipliers `red`. -/
noncomputable def falconSolve (q : ℤ) (red : ∀ k, TowerRing k → TowerRing k → TowerRing k →
    TowerRing k → TowerRing k) (n : ℕ) (f g : TowerRing n) : Option (TowerRing n × TowerRing n) :=
  solve TowerRing towerLevel (baseSolver q) red n f g

/-- **Correctness of NTRUSolve on the Falcon tower.** Every output of the solver satisfies
`f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ n + 1)`. -/
theorem ntruEq_of_falconSolve_eq_some (q : ℤ)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (n : ℕ) (f g F G : TowerRing n) (h : falconSolve q red n f g = some (F, G)) :
    f * G - g * F = (q : TowerRing n) :=
  ntruEq_of_solve_eq_some TowerRing towerLevel q (baseSolver q) red
    (ntruEq_of_baseSolver_eq_some q) n f g F G h

/-- The abstract solver on the Falcon tower succeeds if and only if the base solver succeeds
on the iterated norms. -/
theorem isSome_solve_iff (base : TowerRing 0 → TowerRing 0 → Option (TowerRing 0 × TowerRing 0))
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k) :
    ∀ (n : ℕ) (f g : TowerRing n),
      (solve TowerRing towerLevel base red n f g).isSome ↔
        (base (iterNorm n f) (iterNorm n g)).isSome := by
  intro n
  induction n with
  | zero => exact fun _ _ ↦ Iff.rfl
  | succ n ih =>
    intro f g
    have h := ih ((towerLevel n).norm f) ((towerLevel n).norm g)
    simp only [solve]
    split <;> next hs => rw [hs] at h; simpa [iterNorm, towerLevel] using h

/-- **The solver succeeds exactly when the resultants are coprime.** -/
theorem isSome_falconSolve_iff (q : ℤ)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (n : ℕ) (f g : TowerRing n) :
    (falconSolve q red n f g).isSome ↔ Int.gcd (bottom n f) (bottom n g) = 1 := by
  rw [falconSolve, isSome_solve_iff, isSome_baseSolver_iff]
  rfl

/-- If `gcd (bottom n f) (bottom n g) = 1`, the solver returns some `(F, G)`, and it
satisfies `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ n + 1)`. -/
theorem exists_falconSolve_eq_some (q : ℤ)
    (red : ∀ k, TowerRing k → TowerRing k → TowerRing k → TowerRing k → TowerRing k)
    (n : ℕ) (f g : TowerRing n) (hgcd : Int.gcd (bottom n f) (bottom n g) = 1) :
    ∃ F G, falconSolve q red n f g = some (F, G) ∧ f * G - g * F = (q : TowerRing n) := by
  obtain ⟨⟨F, G⟩, hFG⟩ :=
    Option.isSome_iff_exists.mp ((isSome_falconSolve_iff q red n f g).mpr hgcd)
  exact ⟨F, G, hFG, ntruEq_of_falconSolve_eq_some q red n f g F G hFG⟩

end FnDsa.Tower
