/-
  An executable NTRUSolve on coefficient lists, *proved* correct against the concrete tower.

  * `evens`, `odds`  : the split `f(X) = a(X²) + X·b(X²)`;
  * `normL`          : the field norm `a² - X·b²`         (refines `Tower.N`, see `toR_normL`);
  * `iotaL`          : `X ↦ X²` (interleave with zeros)    (refines `Tower.ι`, see `toR_iotaL`);
  * `sigmaL`         : `X ↦ -X` (negate odd coefficients) (refines `Tower.σ`, see `toR_sigmaL`);
  * `solveL`         : the recursion, with an arbitrary executable reduction `red`.

  `solveL_correct` : whenever `solveL` returns `(F, G)` on inputs of length `2^n`,
  `f*G - g*F = q` holds in `ℤ[X]/(X^(2^n)+1)` for the denoted elements.
-/
import FnDsaVerif.Coeffs
import FnDsaVerif.Concrete

namespace FnDsa.Coeffs

open FnDsa.Tower Polynomial

/-! ### Executable building blocks -/

mutual
/-- Coefficients of even index. -/
def evens : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: odds cs
/-- Coefficients of odd index. -/
def odds : List ℤ → List ℤ
  | [] => []
  | _ :: cs => evens cs
end

/-- Field norm on coefficient lists: `a² - X·b²` where `f = a(X²) + X·b(X²)`. -/
def normL (l : List ℤ) : List ℤ :=
  sub (mul (evens l) (evens l)) (mulX (mul (odds l) (odds l)))

/-- `X ↦ X²`: interleave with zeros. -/
def iotaL : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: iotaL cs

/-- `X ↦ -X`: negate the coefficients of odd index. -/
def sigmaL : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: (sigmaL cs).map (- ·)

/-- Base case over `ℤ` (one coefficient): extended gcd. -/
def baseL (q : ℤ) : List ℤ → List ℤ → Option (List ℤ × List ℤ)
  | [a], [b] => if Int.gcd a b = 1 then some ([-q * Int.gcdB a b], [q * Int.gcdA a b]) else none
  | _, _ => none

/-- Executable NTRUSolve. `red f g F G` is the size-reduction multiplier (any list). -/
def solveL (q : ℤ) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) :
    ℕ → List ℤ → List ℤ → Option (List ℤ × List ℤ)
  | 0, f, g => baseL q f g
  | n + 1, f, g =>
    match solveL q red n (normL f) (normL g) with
    | none => none
    | some (F', G') =>
      let F := mul (iotaL F') (sigmaL g)
      let G := mul (iotaL G') (sigmaL f)
      let k := red f g F G
      some (sub F (mul k f), sub G (mul k g))

/-! ### Lengths -/

theorem length_evens_odds : ∀ l : List ℤ,
    (evens l).length = (l.length + 1) / 2 ∧ (odds l).length = l.length / 2
  | [] => by simp [evens, odds]
  | c :: cs => by
    obtain ⟨h1, h2⟩ := length_evens_odds cs
    simp only [evens, odds, List.length_cons, h1, h2]
    refine ⟨?_, ?_⟩ <;> first | omega | trivial

@[simp] theorem length_sigmaL : ∀ l : List ℤ, (sigmaL l).length = l.length
  | [] => rfl
  | c :: cs => by simp [sigmaL, length_sigmaL cs]

theorem length_evens_pow (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (evens l).length = 2 ^ n := by
  rw [(length_evens_odds l).1, h, pow_succ]; omega

theorem length_odds_pow (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (odds l).length = 2 ^ n := by
  rw [(length_evens_odds l).2, h, pow_succ]; omega

theorem length_normL (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (normL l).length = 2 ^ n := by
  simp [normL, length_evens_pow n l h, length_odds_pow n l h]

/-! ### Refinement lemmas -/

/-- The polynomial with coefficient list `l`. -/
noncomputable def P : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * P cs

theorem toR_eq_mk (n : ℕ) : ∀ l : List ℤ, toR n l = AdjoinRoot.mk (φ n) (P l)
  | [] => by simp [toR, P]
  | c :: cs => by
    rw [toR, P, toR_eq_mk n cs, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl

theorem P_decomp : ∀ l : List ℤ, P l = expand ℤ 2 (P (evens l)) + X * expand ℤ 2 (P (odds l))
  | [] => by simp [P, evens, odds]
  | c :: cs => by
    have ih := P_decomp cs
    simp only [P, evens, odds, map_add, map_mul, expand_C, expand_X]
    rw [ih]; ring

theorem ev_P (l : List ℤ) : ev (P l) = P (evens l) := by rw [P_decomp l, ev_decomp]

theorem od_P (l : List ℤ) : od (P l) = P (odds l) := by rw [P_decomp l, od_decomp]

theorem toR_normL (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    toR n (normL l) = N n (toR (n + 1) l) := by
  have he := length_evens_pow n l h
  have ho := length_odds_pow n l h
  rw [toR_eq_mk (n + 1), N_mk, normPoly, ev_P, od_P, normL,
    toR_sub n _ _ (by simp [he, ho]), toR_mul n _ he, toR_mulX n _ (by simp [ho]),
    toR_mul n _ ho, toR_eq_mk n (evens l), toR_eq_mk n (odds l)]
  simp only [map_sub, map_pow, map_mul, AdjoinRoot.mk_X]
  ring

theorem toR_iotaL (n : ℕ) : ∀ l : List ℤ, toR (n + 1) (iotaL l) = ι n (toR n l)
  | [] => by simp [toR, iotaL]
  | c :: cs => by
    rw [iotaL, toR, toR, toR_iotaL n cs, toR, map_add, map_mul, ι_x, map_intCast]
    push_cast; ring

theorem toR_neg (n : ℕ) : ∀ l : List ℤ, toR n (l.map (- ·)) = -toR n l
  | [] => by simp [toR]
  | c :: cs => by
    rw [List.map_cons, toR, toR, toR_neg n cs]; push_cast; ring

theorem toR_sigmaL (n : ℕ) : ∀ l : List ℤ, toR (n + 1) (sigmaL l) = σ n (toR (n + 1) l)
  | [] => by simp [toR, sigmaL]
  | c :: cs => by
    rw [sigmaL, toR, toR_neg, toR_sigmaL n cs, toR, map_add, map_mul, σ_x, map_intCast]
    ring

theorem baseL_correct (q : ℤ) (f g F G : List ℤ) (h : baseL q f g = some (F, G)) :
    NtruEq q (toR 0 f) (toR 0 g) (toR 0 F) (toR 0 G) := by
  unfold baseL at h
  split at h
  · rename_i a b
    split_ifs at h with hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have key := baseSolver_correct q (a : R 0) (b : R 0) ((-q * Int.gcdB a b : ℤ) : R 0)
      ((q * Int.gcdA a b : ℤ) : R 0) (by
        simp only [baseSolver, map_intCast, Int.cast_id, hg, ite_true])
    simpa [toR] using key
  · cases h

/-! ### Correctness -/

/-- **Correctness of the executable solver.** For inputs with `2^n` coefficients, every
output satisfies `f*G - g*F = q` in `ℤ[X]/(X^(2^n)+1)`, for any reduction `red`. -/
theorem solveL_correct (q : ℤ) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) :
    ∀ (n : ℕ) (f g F G : List ℤ), f.length = 2 ^ n → g.length = 2 ^ n →
      solveL q red n f g = some (F, G) →
      NtruEq q (toR n f) (toR n g) (toR n F) (toR n G) := by
  intro n
  induction n with
  | zero => intro f g F G _ _ h; exact baseL_correct q f g F G h
  | succ n ih =>
    intro f g F G hf hg h
    simp only [solveL] at h
    split at h
    · cases h
    · rename_i F' G' hprev
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlow := ih _ _ _ _ (length_normL n f hf) (length_normL n g hg) hprev
      rw [toR_normL n f hf, toR_normL n g hg] at hlow
      have hlift := lift_preserves (level n) hlow
      have hred := reduce_preserves (toR (n + 1) (red f g (mul (iotaL F') (sigmaL g))
        (mul (iotaL G') (sigmaL f)))) hlift
      simp only [level] at hred
      rw [toR_sub _ _ _ (by simp [hf, hg]), toR_sub _ _ _ (by simp [hf, hg]),
        toR_mul _ _ hf, toR_mul _ _ hg, toR_mul _ _ (by simp [hg]),
        toR_mul _ _ (by simp [hf]), toR_iotaL, toR_iotaL, toR_sigmaL, toR_sigmaL]
      exact hred

end FnDsa.Coeffs
