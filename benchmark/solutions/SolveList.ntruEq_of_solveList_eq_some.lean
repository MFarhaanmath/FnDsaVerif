/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.Coeffs
import FnDsaVerif.Solver

/-!
# An executable NTRUSolve on coefficient lists

This file defines NTRUSolve on coefficient lists and proves it correct against the Falcon
tower, by showing that each list operation refines the corresponding map of the tower.

## Main definitions

* `FnDsa.Coeffs.evens`, `FnDsa.Coeffs.odds`: the split `f(X) = a(X ^ 2) + X * b(X ^ 2)`.
* `FnDsa.Coeffs.normList`: the field norm `a ^ 2 - X * b ^ 2`.
* `FnDsa.Coeffs.embedList`: `X ↦ X ^ 2` (interleave with zeros).
* `FnDsa.Coeffs.conjList`: `X ↦ -X` (negate the odd coefficients).
* `FnDsa.Coeffs.solveList q red n`: the recursion, with an arbitrary executable reduction.

## Main statements

* `FnDsa.Coeffs.toTowerRing_normList`, `FnDsa.Coeffs.toTowerRing_embedList`,
  `FnDsa.Coeffs.toTowerRing_conjList`: the list operations refine `fieldNorm`, `embed` and
  `conj`.
* `FnDsa.Coeffs.ntruEq_of_solveList_eq_some`: for inputs of length `2 ^ n`, every output
  satisfies `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ n + 1)`.
-/

namespace FnDsa.Coeffs

open FnDsa.Tower Polynomial

/-! ### Executable building blocks -/

mutual
/-- The coefficients of even index. -/
def evens : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: odds cs
/-- The coefficients of odd index. -/
def odds : List ℤ → List ℤ
  | [] => []
  | _ :: cs => evens cs
end

/-- The field norm on coefficient lists: `a ^ 2 - X * b ^ 2` where
`f = a(X ^ 2) + X * b(X ^ 2)`. -/
def normList (l : List ℤ) : List ℤ :=
  sub (mul (evens l) (evens l)) (mulX (mul (odds l) (odds l)))

/-- The embedding `X ↦ X ^ 2`: interleave with zeros. -/
def embedList : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: embedList cs

/-- The conjugation `X ↦ -X`: negate the coefficients of odd index. -/
def conjList : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: (conjList cs).map (- ·)

/-- The base case over `ℤ` (one coefficient): extended gcd. -/
def baseSolveList (q : ℤ) : List ℤ → List ℤ → Option (List ℤ × List ℤ)
  | [a], [b] =>
    if Int.gcd a b = 1 then some ([-q * Int.gcdB a b], [q * Int.gcdA a b]) else none
  | _, _ => none

/-- Executable NTRUSolve. `red f g F G` is the size-reduction multiplier (any list). -/
def solveList (q : ℤ) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) :
    ℕ → List ℤ → List ℤ → Option (List ℤ × List ℤ)
  | 0, f, g => baseSolveList q f g
  | n + 1, f, g =>
    match solveList q red n (normList f) (normList g) with
    | none => none
    | some (F', G') =>
      let F := mul (embedList F') (conjList g)
      let G := mul (embedList G') (conjList f)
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

@[simp]
theorem length_conjList : ∀ l : List ℤ, (conjList l).length = l.length
  | [] => rfl
  | c :: cs => by simp [conjList, length_conjList cs]

theorem length_evens_of_length_eq (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (evens l).length = 2 ^ n := by
  rw [(length_evens_odds l).1, h, pow_succ]
  omega

theorem length_odds_of_length_eq (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (odds l).length = 2 ^ n := by
  rw [(length_evens_odds l).2, h, pow_succ]
  omega

theorem length_normList (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    (normList l).length = 2 ^ n := by
  simp [normList, length_evens_of_length_eq n l h, length_odds_of_length_eq n l h]

/-! ### Refinement lemmas -/

/-- The integer polynomial with coefficient list `l`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

theorem toTowerRing_eq_mk (n : ℕ) :
    ∀ l : List ℤ, toTowerRing n l = AdjoinRoot.mk (towerPoly n) (toPoly l)
  | [] => by simp [toTowerRing, toPoly]
  | c :: cs => by
    rw [toTowerRing, toPoly, toTowerRing_eq_mk n cs, map_add, map_mul, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    rfl

theorem toPoly_eq_expand_add : ∀ l : List ℤ,
    toPoly l = expand ℤ 2 (toPoly (evens l)) + X * expand ℤ 2 (toPoly (odds l))
  | [] => by simp [toPoly, evens, odds]
  | c :: cs => by
    have ih := toPoly_eq_expand_add cs
    simp only [toPoly, evens, odds, map_add, map_mul, expand_C, expand_X]
    rw [ih]
    ring

theorem evenPart_toPoly (l : List ℤ) : evenPart (toPoly l) = toPoly (evens l) := by
  rw [toPoly_eq_expand_add l, evenPart_expand_add]

theorem oddPart_toPoly (l : List ℤ) : oddPart (toPoly l) = toPoly (odds l) := by
  rw [toPoly_eq_expand_add l, oddPart_expand_add]

theorem toTowerRing_normList (n : ℕ) (l : List ℤ) (h : l.length = 2 ^ (n + 1)) :
    toTowerRing n (normList l) = fieldNorm n (toTowerRing (n + 1) l) := by
  have he := length_evens_of_length_eq n l h
  have ho := length_odds_of_length_eq n l h
  rw [toTowerRing_eq_mk (n + 1), fieldNorm_mk, normPoly, evenPart_toPoly, oddPart_toPoly,
    normList, toTowerRing_sub n _ _ (by simp [he, ho]), toTowerRing_mul n _ he,
    toTowerRing_mulX n _ (by simp [ho]), toTowerRing_mul n _ ho,
    toTowerRing_eq_mk n (evens l), toTowerRing_eq_mk n (odds l)]
  simp only [map_sub, map_pow, map_mul, AdjoinRoot.mk_X]
  ring

theorem toTowerRing_embedList (n : ℕ) :
    ∀ l : List ℤ, toTowerRing (n + 1) (embedList l) = embed n (toTowerRing n l)
  | [] => by simp [toTowerRing, embedList]
  | c :: cs => by
    rw [embedList, toTowerRing, toTowerRing, toTowerRing_embedList n cs, toTowerRing, map_add,
      map_mul, embed_gen, map_intCast]
    push_cast
    ring

theorem toTowerRing_map_neg (n : ℕ) :
    ∀ l : List ℤ, toTowerRing n (l.map (- ·)) = -toTowerRing n l
  | [] => by simp [toTowerRing]
  | c :: cs => by
    rw [List.map_cons, toTowerRing, toTowerRing, toTowerRing_map_neg n cs]
    push_cast
    ring

theorem toTowerRing_conjList (n : ℕ) :
    ∀ l : List ℤ, toTowerRing (n + 1) (conjList l) = conj n (toTowerRing (n + 1) l)
  | [] => by simp [toTowerRing, conjList]
  | c :: cs => by
    rw [conjList, toTowerRing, toTowerRing_map_neg, toTowerRing_conjList n cs, toTowerRing,
      map_add, map_mul, conj_gen, map_intCast]
    ring

theorem ntruEq_of_baseSolveList_eq_some (q : ℤ) (f g F G : List ℤ)
    (h : baseSolveList q f g = some (F, G)) :
    NtruEq q (toTowerRing 0 f) (toTowerRing 0 g) (toTowerRing 0 F) (toTowerRing 0 G) := by
  unfold baseSolveList at h
  split at h
  next a b =>
    split_ifs at h with hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have key := ntruEq_of_baseSolver_eq_some q (a : TowerRing 0) (b : TowerRing 0)
      ((-q * Int.gcdB a b : ℤ) : TowerRing 0) ((q * Int.gcdA a b : ℤ) : TowerRing 0) (by
        simp only [baseSolver, map_intCast, Int.cast_id, hg, ite_true])
    simpa [toTowerRing] using key
  next => cases h

/-! ### Correctness -/

/-- **Correctness of the executable solver.** For inputs with `2 ^ n` coefficients, every
output satisfies `f * G - g * F = q` in `ℤ[X]/(X ^ 2 ^ n + 1)`, for any reduction `red`. -/
theorem ntruEq_of_solveList_eq_some (q : ℤ)
    (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) :
    ∀ (n : ℕ) (f g F G : List ℤ), f.length = 2 ^ n → g.length = 2 ^ n →
      solveList q red n f g = some (F, G) →
      NtruEq q (toTowerRing n f) (toTowerRing n g) (toTowerRing n F) (toTowerRing n G) := by
  intro n
  induction n with
  | zero => exact fun f g F G _ _ h ↦ ntruEq_of_baseSolveList_eq_some q f g F G h
  | succ n ih =>
    intro f g F G hf hg h
    simp only [solveList] at h
    split at h
    next => cases h
    next F' G' hprev =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlow := ih _ _ _ _ (length_normList n f hf) (length_normList n g hg) hprev
      rw [toTowerRing_normList n f hf, toTowerRing_normList n g hg] at hlow
      have hred := (hlow.lift (towerLevel n)).reduce (toTowerRing (n + 1)
        (red f g (mul (embedList F') (conjList g)) (mul (embedList G') (conjList f))))
      simp only [towerLevel] at hred
      rw [toTowerRing_sub _ _ _ (by simp [hf, hg]), toTowerRing_sub _ _ _ (by simp [hf, hg]),
        toTowerRing_mul _ _ hf, toTowerRing_mul _ _ hg, toTowerRing_mul _ _ (by simp [hg]),
        toTowerRing_mul _ _ (by simp [hf]), toTowerRing_embedList, toTowerRing_embedList,
        toTowerRing_conjList, toTowerRing_conjList]
      exact hred

end FnDsa.Coeffs
