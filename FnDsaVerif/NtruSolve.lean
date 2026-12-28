/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic correctness of NTRUSolve

FN-DSA (Falcon) key generation completes a short pair `(f, g)` to a basis by solving the
NTRU equation `f * G - g * F = q`. It uses a tower of rings
`ℤ = R₀ ⊂ R₁ ⊂ ⋯ ⊂ Rₙ = ℤ[X]/(X ^ 2 ^ n + 1)`: it maps `(f, g)` down with the field norm,
solves over `ℤ` with an extended gcd, lifts the solution back up and size-reduces it with
Babai's rounding step.

This file proves that the recursion is correct for an abstract tower. Each level is a
`TowerLevel`: an embedding `embed : S →+* R`, a conjugation `conj : R →+* R` and a norm
`norm : R → S` with `embed (norm f) = f * conj f`. The concrete Falcon tower is in
`FnDsaVerif.Tower`.

## Main definitions

* `FnDsa.NtruEq q f g F G`: the NTRU equation `f * G - g * F = q`.
* `FnDsa.TowerLevel S R`: one level of the tower.
* `FnDsa.solve`: abstract NTRUSolve, given a base solver and the size-reduction multipliers.

## Main statements

* `FnDsa.NtruEq.reduce`: size reduction by *any* multiplier preserves the equation, so
  rounding errors in computing the multiplier can only affect the size of the output.
* `FnDsa.NtruEq.of_bezout`: the base case over `ℤ`.
* `FnDsa.NtruEq.lift`: lifting through one level of the tower preserves the equation.
* `FnDsa.ntruEq_of_solve_eq_some`: every output of `solve` satisfies the equation.

## References

* P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest,
  T. Ricosset, G. Seiler, W. Whyte, Z. Zhang, *Falcon: Fast-Fourier Lattice-based Compact
  Signatures over NTRU*.
* T. Pornin, T. Prest, *More Efficient Algorithms for the NTRU Key Generation using the
  Field Norm*, PKC 2019.
-/

namespace FnDsa

section NtruEq

variable {R : Type*} [CommRing R]

/-- The NTRU equation `f * G - g * F = q` in a commutative ring. -/
def NtruEq (q : ℤ) (f g F G : R) : Prop :=
  f * G - g * F = (q : R)

/-- Size reduction: subtracting any multiple `k • (f, g)` from `(F, G)` preserves the NTRU
equation. This is the step Falcon's `Reduce` repeats. -/
theorem NtruEq.reduce {q : ℤ} {f g F G : R} (h : NtruEq q f g F G) (k : R) :
    NtruEq q f g (F - k * f) (G - k * g) := by
  unfold NtruEq at *
  linear_combination h

/-- The base case over `ℤ`: if `u * f + v * g = 1` (Bézout), then `(F, G) = (-q * v, q * u)`
solves the NTRU equation. -/
theorem NtruEq.of_bezout {q f g u v : ℤ} (h : u * f + v * g = 1) :
    NtruEq q f g (-q * v) (q * u) := by
  unfold NtruEq
  push_cast
  linear_combination q * h

end NtruEq

/-- One level `S ⊂ R` of Falcon's tower of rings. -/
structure TowerLevel (S R : Type*) [CommRing S] [CommRing R] where
  /-- The embedding of the smaller ring (in Falcon, `X ↦ X ^ 2`). -/
  embed : S →+* R
  /-- The conjugation (in Falcon, `X ↦ -X`). -/
  conj : R →+* R
  /-- The field norm down to the smaller ring. -/
  norm : R → S
  /-- The defining law of the field norm. -/
  embed_norm : ∀ f, embed (norm f) = f * conj f

/-- Lifting: if `(F', G')` solves the equation for the norms `(norm f, norm g)`, then
`(embed F' * conj g, embed G' * conj f)` solves it for `(f, g)`. -/
theorem NtruEq.lift {S R : Type*} [CommRing S] [CommRing R] (L : TowerLevel S R) {q : ℤ}
    {f g : R} {F' G' : S} (h : NtruEq q (L.norm f) (L.norm g) F' G') :
    NtruEq q f g (L.embed F' * L.conj g) (L.embed G' * L.conj f) := by
  unfold NtruEq at *
  have h' := congrArg L.embed h
  rw [map_sub, map_mul, map_mul, L.embed_norm, L.embed_norm, map_intCast] at h'
  linear_combination h'

section Solver

variable (T : ℕ → Type*) [∀ k, CommRing (T k)] (L : ∀ k, TowerLevel (T k) (T (k + 1)))

/-- Abstract NTRUSolve at level `n` of the tower `T` with levels `L`.

* `base` solves the equation at level `0` (in Falcon: an extended gcd over `ℤ`);
* `red k f g F G` is the size-reduction multiplier at level `k`. Any value is allowed: in
  practice it is computed with floating or fixed point arithmetic. -/
def solve (base : T 0 → T 0 → Option (T 0 × T 0))
    (red : ∀ k, T k → T k → T k → T k → T k) :
    (n : ℕ) → T n → T n → Option (T n × T n)
  | 0, f, g => base f g
  | n + 1, f, g =>
    match solve base red n ((L n).norm f) ((L n).norm g) with
    | none => none
    | some (F', G') =>
      let F := (L n).embed F' * (L n).conj g
      let G := (L n).embed G' * (L n).conj f
      let k := red (n + 1) f g F G
      some (F - k * f, G - k * g)

/-- **Algebraic correctness of NTRUSolve.** If the base solver is correct, every output of
`solve` satisfies the NTRU equation, at every level of the tower and for all reduction
multipliers. -/
theorem ntruEq_of_solve_eq_some (q : ℤ) (base : T 0 → T 0 → Option (T 0 × T 0))
    (red : ∀ k, T k → T k → T k → T k → T k)
    (hbase : ∀ f g F G, base f g = some (F, G) → NtruEq q f g F G) :
    ∀ (n : ℕ) (f g F G : T n), solve T L base red n f g = some (F, G) → NtruEq q f g F G := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro f g F G hs
    simp only [solve] at hs
    split at hs
    next => cases hs
    next F' G' hprev =>
      cases hs
      exact ((ih _ _ _ _ hprev).lift (L n)).reduce _

end Solver

end FnDsa
