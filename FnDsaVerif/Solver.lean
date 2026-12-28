/-
  T3. The concrete corollary: `solve_correct` instantiated with Falcon's tower
  `R k = ℤ[X]/(X^(2^k)+1)` (from `Tower.lean`) and the extended-gcd base solver.

  * `falconSolve_correct` : every output `(F, G)` satisfies `f*G - g*F = q` in
    `ℤ[X]/(X^(2^n)+1)`, whatever the Babai multipliers `red` are;
  * `falconSolve_isSome_iff` : the solver succeeds iff
    `gcd (N…N f) (N…N g) = 1` at level 0;
  * `falconSolve_exists` : under that gcd condition a solution is returned.
-/
import FnDsaVerif.Tower

namespace FnDsa.Tower

/-- The iterated field norm `N ∘ … ∘ N : R n → R 0`. -/
noncomputable def normDown : (n : ℕ) → R n → R 0
  | 0, f => f
  | n + 1, f => normDown n (N n f)

/-- The integer at the bottom of the tower, `R0Equiv (N…N f)`. -/
noncomputable def bottom (n : ℕ) (f : R n) : ℤ := R0Equiv (normDown n f)

/-- The base solver over `R 0 ≅ ℤ`: if `gcd a b = 1` with Bézout `a·u + b·v = 1`
(`u = Int.gcdA a b`, `v = Int.gcdB a b`), return `(F, G) = (-q v, q u)`. -/
noncomputable def baseSolver (q : ℤ) (f g : R 0) : Option (R 0 × R 0) :=
  if Int.gcd (R0Equiv f) (R0Equiv g) = 1 then
    some (((-q * Int.gcdB (R0Equiv f) (R0Equiv g) : ℤ) : R 0),
          ((q * Int.gcdA (R0Equiv f) (R0Equiv g) : ℤ) : R 0))
  else none

/-- The base solver succeeds exactly when the gcd is `1`. -/
theorem baseSolver_isSome_iff (q : ℤ) (f g : R 0) :
    (baseSolver q f g).isSome ↔ Int.gcd (R0Equiv f) (R0Equiv g) = 1 := by
  unfold baseSolver
  split_ifs with h <;> simp [h]

/-- The base solver is correct. -/
theorem baseSolver_correct (q : ℤ) :
    ∀ f g F G, baseSolver q f g = some (F, G) → NtruEq q f g F G := by
  intro f g F G h
  unfold baseSolver at h
  split_ifs at h with hg
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold NtruEq
  apply R0Equiv.injective
  have hb := Int.gcd_eq_gcd_ab (R0Equiv f) (R0Equiv g)
  rw [hg] at hb
  simp only [map_sub, map_mul, map_intCast, Int.cast_id]
  push_cast at hb
  linear_combination (-q) * hb

/-- Falcon's NTRUSolve on the concrete tower, with arbitrary Babai multipliers `red`. -/
noncomputable def falconSolve (q : ℤ) (red : ∀ k, R k → R k → R k → R k → R k)
    (n : ℕ) (f g : R n) : Option (R n × R n) :=
  solve R level (baseSolver q) red n f g

/-- **Concrete correctness of NTRUSolve.** Every output of the solver on
`ℤ[X]/(X^(2^n)+1)` satisfies `f * G - g * F = q`. -/
theorem falconSolve_correct (q : ℤ) (red : ∀ k, R k → R k → R k → R k → R k)
    (n : ℕ) (f g F G : R n) (h : falconSolve q red n f g = some (F, G)) :
    f * G - g * F = (q : R n) :=
  solve_correct R level q (baseSolver q) red (baseSolver_correct q) n f g F G h

/-- The abstract solver succeeds iff the base solver succeeds on the iterated norms. -/
theorem solve_isSome_iff (base : R 0 → R 0 → Option (R 0 × R 0))
    (red : ∀ k, R k → R k → R k → R k → R k) :
    ∀ (n : ℕ) (f g : R n),
      (solve R level base red n f g).isSome ↔ (base (normDown n f) (normDown n g)).isSome := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    have h := ih ((level n).N f) ((level n).N g)
    simp only [solve]
    split <;> rename_i hs <;> rw [hs] at h <;> simpa [normDown, level] using h

/-- **The solver succeeds exactly when the resultants are coprime**
(`bottom n f = R0Equiv (N…N f)`). -/
theorem falconSolve_isSome_iff (q : ℤ) (red : ∀ k, R k → R k → R k → R k → R k)
    (n : ℕ) (f g : R n) :
    (falconSolve q red n f g).isSome ↔ Int.gcd (bottom n f) (bottom n g) = 1 := by
  rw [falconSolve, solve_isSome_iff, baseSolver_isSome_iff]
  rfl

/-- **T3 main theorem.** If `gcd (N…N f) (N…N g) = 1` at level 0 then the solver
returns some `(F, G)`, and every such pair satisfies `f*G - g*F = q`
in `ℤ[X]/(X^(2^n)+1)`. -/
theorem falconSolve_exists (q : ℤ) (red : ∀ k, R k → R k → R k → R k → R k)
    (n : ℕ) (f g : R n) (hgcd : Int.gcd (bottom n f) (bottom n g) = 1) :
    ∃ F G, falconSolve q red n f g = some (F, G) ∧ f * G - g * F = (q : R n) := by
  obtain ⟨⟨F, G⟩, hFG⟩ :=
    Option.isSome_iff_exists.mp ((falconSolve_isSome_iff q red n f g).mpr hgcd)
  exact ⟨F, G, hFG, falconSolve_correct q red n f g F G hFG⟩

end FnDsa.Tower
