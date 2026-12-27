/-
  FN-DSA (Falcon) key generation: correctness of NTRUSolve.

  Goal: for the output (F, G) of NTRUSolve on (f, g),
      f * G - g * F = q        (the NTRU equation)

  Falcon solves this by a tower of rings
      ℤ = R₀ ⊂ R₁ ⊂ … ⊂ Rₙ = ℤ[x]/(x^(2^n)+1),
  mapping (f, g) down with the field norm N, solving over ℤ with an
  extended gcd, lifting back up, and size-reducing with Babai's step.

  This file proves the *algebraic* correctness of that recursion for an
  abstract tower. Each level is described by three maps and one law:
    ι : R_k → R_{k+1}   embedding (x ↦ x²), a ring hom
    σ : R_{k+1} → R_{k+1} conjugation (x ↦ -x), a ring hom
    N : R_{k+1} → R_k   field norm, with  ι (N f) = f * σ f
  Instantiating the tower with the concrete Falcon rings (and proving the
  law for them) is the next file; it is NOT done here.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Hom.Defs

namespace FnDsa

/-- The NTRU equation `f * G - g * F = q` in a commutative ring. -/
def NtruEq {R : Type*} [CommRing R] (q : ℤ) (f g F G : R) : Prop :=
  f * G - g * F = (q : R)

/-! ### Step 1: size reduction (Babai) never breaks the equation -/

/-- Subtracting any multiple `k • (f, g)` from `(F, G)` preserves the equation.
This is the step Falcon's `Reduce` repeats; correctness holds for **any** `k`,
so rounding errors in computing `k` cannot break the equation, only the size. -/
theorem reduce_preserves {R : Type*} [CommRing R] {q : ℤ} {f g F G : R} (k : R)
    (h : NtruEq q f g F G) : NtruEq q f g (F - k * f) (G - k * g) := by
  unfold NtruEq at *
  linear_combination h

/-! ### Step 2: base case over ℤ (extended gcd) -/

/-- If `u * f + v * g = 1` (Bézout, from the extended gcd), then
`(F, G) = (-q v, q u)` solves the NTRU equation over ℤ. -/
theorem base_case {q f g u v : ℤ} (h : u * f + v * g = 1) :
    NtruEq q f g (-q * v) (q * u) := by
  unfold NtruEq
  push_cast
  linear_combination q * h

/-! ### Step 3: lifting through one level of the tower -/

/-- One level of Falcon's tower of rings. -/
structure TowerLevel (S R : Type*) [CommRing S] [CommRing R] where
  /-- embedding of the smaller ring (x ↦ x²) -/
  ι : S →+* R
  /-- conjugation (x ↦ -x) -/
  σ : R →+* R
  /-- field norm down to the smaller ring -/
  N : R → S
  /-- defining law of the field norm -/
  hN : ∀ f, ι (N f) = f * σ f

/-- **Lifting lemma.** If `(F', G')` solves the equation for the norms
`(N f, N g)`, then `(ι F' * σ g, ι G' * σ f)` solves it for `(f, g)`. -/
theorem lift_preserves {S R : Type*} [CommRing S] [CommRing R] (L : TowerLevel S R)
    {q : ℤ} {f g : R} {F' G' : S} (h : NtruEq q (L.N f) (L.N g) F' G') :
    NtruEq q f g (L.ι F' * L.σ g) (L.ι G' * L.σ f) := by
  unfold NtruEq at *
  have h' := congrArg L.ι h
  rw [map_sub, map_mul, map_mul, L.hN, L.hN, map_intCast] at h'
  linear_combination h'

/-! ### Step 4: the whole recursion -/

section Solver

variable (T : ℕ → Type*) [∀ k, CommRing (T k)]
  (L : ∀ k, TowerLevel (T k) (T (k + 1)))

/-- Abstract NTRUSolve on level `n`.
* `base` solves the equation at level 0 (in Falcon: extended gcd over ℤ),
* `red k f g F G` returns the Babai multiplier at level `k` (any value is allowed:
  it is computed with floating or fixed point in practice). -/
def solve (base : T 0 → T 0 → Option (T 0 × T 0))
    (red : ∀ k, T k → T k → T k → T k → T k) :
    (n : ℕ) → T n → T n → Option (T n × T n)
  | 0, f, g => base f g
  | n + 1, f, g =>
    match solve base red n ((L n).N f) ((L n).N g) with
    | none => none
    | some (F', G') =>
      let F := (L n).ι F' * (L n).σ g
      let G := (L n).ι G' * (L n).σ f
      let k := red (n + 1) f g F G
      some (F - k * f, G - k * g)

/-- **Main theorem (algebraic correctness of NTRUSolve).**
If the base solver is correct, every output of the recursive solver
satisfies the NTRU equation, at every level of the tower, whatever the
reduction multipliers are. -/
theorem solve_correct (q : ℤ) (base : T 0 → T 0 → Option (T 0 × T 0))
    (red : ∀ k, T k → T k → T k → T k → T k)
    (hbase : ∀ f g F G, base f g = some (F, G) → NtruEq q f g F G) :
    ∀ (n : ℕ) (f g F G : T n),
      solve T L base red n f g = some (F, G) → NtruEq q f g F G := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro f g F G hs
    simp only [solve] at hs
    split at hs
    · cases hs
    · rename_i F' G' hprev
      cases hs
      exact reduce_preserves _ (lift_preserves (L n) (ih _ _ _ _ hprev))

end Solver

end FnDsa
