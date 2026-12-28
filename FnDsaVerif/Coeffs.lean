/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.Tower

/-!
# A verified checker for the NTRU equation on coefficient lists

An element of `TowerRing n = ℤ[X]/(X ^ 2 ^ n + 1)` is given by its `2 ^ n` integer
coefficients, lowest degree first. This file defines executable negacyclic arithmetic on such
lists and an executable NTRU check, and proves them sound.

## Main definitions

* `FnDsa.Coeffs.toTowerRing n l`: the element of `TowerRing n` with coefficient list `l`.
* `FnDsa.Coeffs.mul`: the executable negacyclic product.
* `FnDsa.Coeffs.checkNtru n q f g F G`: decides `f * G - g * F = q` on coefficient lists.

## Main statements

* `FnDsa.Coeffs.toTowerRing_mul`: `mul` is multiplication in `TowerRing n`.
* `FnDsa.Coeffs.ntruEq_of_checkNtru`: if the check passes, the NTRU equation holds for the
  denoted elements. This is the bridge from any executable NTRU solver to the proved
  specification.
-/

namespace FnDsa.Coeffs

open FnDsa.Tower

/-- The element of `TowerRing n` with coefficient list `l` (lowest degree first). -/
noncomputable def toTowerRing (n : ℕ) : List ℤ → TowerRing n
  | [] => 0
  | c :: cs => (c : TowerRing n) + gen n * toTowerRing n cs

/-! ### Executable negacyclic arithmetic -/

/-- Coefficientwise sum. -/
def add (l l' : List ℤ) : List ℤ := List.zipWith (· + ·) l l'

/-- Coefficientwise difference. -/
def sub (l l' : List ℤ) : List ℤ := List.zipWith (· - ·) l l'

/-- Scalar multiple. -/
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- Multiplication by `X` modulo `X ^ N + 1`, where `N` is the length: rotate, negating the
top coefficient. -/
def mulX (l : List ℤ) : List ℤ :=
  match l.reverse with
  | [] => []
  | a :: r => -a :: r.reverse

/-- The negacyclic product (schoolbook, Horner in the first argument). The result has the
length of the second argument. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], b => List.replicate b.length 0
  | a :: as, b => add (smul a b) (mulX (mul as b))

/-- The constant polynomial `c` with `N` coefficients. -/
def const (N : ℕ) (c : ℤ) : List ℤ := c :: List.replicate (N - 1) 0

/-- The executable NTRU check: all four lists have `2 ^ n` coefficients and
`f * G - g * F = q` holds coefficientwise modulo `X ^ 2 ^ n + 1`. -/
def checkNtru (n : ℕ) (q : ℤ) (f g F G : List ℤ) : Bool :=
  f.length == 2 ^ n && g.length == 2 ^ n && F.length == 2 ^ n && G.length == 2 ^ n &&
    sub (mul f G) (mul g F) == const (2 ^ n) q

/-! ### Lengths -/

@[simp]
theorem length_add (l l' : List ℤ) : (add l l').length = min l.length l'.length := by
  simp [add]

@[simp]
theorem length_sub (l l' : List ℤ) : (sub l l').length = min l.length l'.length := by
  simp [sub]

@[simp]
theorem length_smul (c : ℤ) (l : List ℤ) : (smul c l).length = l.length := by
  simp [smul]

@[simp]
theorem length_mulX (l : List ℤ) : (mulX l).length = l.length := by
  unfold mulX
  split
  next h =>
    rw [List.reverse_eq_nil_iff] at h
    simp [h]
  next a r h =>
    have := congrArg List.length h
    simp only [List.length_reverse, List.length_cons] at this
    simp [this]

@[simp]
theorem length_mul (a b : List ℤ) : (mul a b).length = b.length := by
  induction a with
  | nil => simp [mul]
  | cons c as ih => simp [mul, ih]

/-! ### Soundness of the arithmetic -/

theorem toTowerRing_append (n : ℕ) (l l' : List ℤ) :
    toTowerRing n (l ++ l') = toTowerRing n l + gen n ^ l.length * toTowerRing n l' := by
  induction l with
  | nil => simp [toTowerRing]
  | cons c cs ih =>
    simp only [List.cons_append, toTowerRing, ih, List.length_cons]
    ring

theorem toTowerRing_add (n : ℕ) : ∀ (l l' : List ℤ), l.length = l'.length →
    toTowerRing n (add l l') = toTowerRing n l + toTowerRing n l'
  | [], [], _ => by simp [add, toTowerRing]
  | c :: cs, c' :: cs', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := toTowerRing_add n cs cs' h
    simp only [add, List.zipWith_cons_cons, toTowerRing] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem toTowerRing_sub (n : ℕ) : ∀ (l l' : List ℤ), l.length = l'.length →
    toTowerRing n (sub l l') = toTowerRing n l - toTowerRing n l'
  | [], [], _ => by simp [sub, toTowerRing]
  | c :: cs, c' :: cs', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := toTowerRing_sub n cs cs' h
    simp only [sub, List.zipWith_cons_cons, toTowerRing] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem toTowerRing_smul (n : ℕ) (c : ℤ) :
    ∀ l : List ℤ, toTowerRing n (smul c l) = c * toTowerRing n l
  | [] => by simp [smul, toTowerRing]
  | d :: ds => by
    have ih := toTowerRing_smul n c ds
    simp only [smul, List.map_cons, toTowerRing] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem toTowerRing_replicate_zero (n m : ℕ) : toTowerRing n (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [toTowerRing]
  | succ m ih => simp [List.replicate_succ, toTowerRing, ih]

theorem toTowerRing_mulX (n : ℕ) (l : List ℤ) (hl : l.length = 2 ^ n) :
    toTowerRing n (mulX l) = gen n * toTowerRing n l := by
  unfold mulX
  split
  next h =>
    rw [List.reverse_eq_nil_iff] at h
    subst h
    exact absurd hl (Nat.two_pow_pos n).ne
  next a r h =>
    have hl' : l = r.reverse ++ [a] := by
      rw [← List.reverse_reverse l, h, List.reverse_cons]
    have hlen : r.reverse.length + 1 = 2 ^ n := by
      rw [hl'] at hl
      simpa using hl
    have hx : gen n ^ (r.reverse.length + 1) = -1 := by
      rw [hlen]
      exact gen_pow_two_pow n
    rw [hl', toTowerRing_append]
    simp only [toTowerRing, mul_zero, add_zero]
    push_cast
    linear_combination (-(a : TowerRing n)) * hx

theorem toTowerRing_mul (n : ℕ) (b : List ℤ) (hb : b.length = 2 ^ n) :
    ∀ a : List ℤ, toTowerRing n (mul a b) = toTowerRing n a * toTowerRing n b
  | [] => by simp [mul, toTowerRing, toTowerRing_replicate_zero]
  | c :: cs => by
    rw [mul, toTowerRing_add, toTowerRing_smul, toTowerRing_mulX, toTowerRing_mul n b hb cs,
      toTowerRing]
    · ring
    all_goals simp [hb]

theorem toTowerRing_const (n N : ℕ) (c : ℤ) : toTowerRing n (const N c) = c := by
  simp [const, toTowerRing, toTowerRing_replicate_zero]

/-- **Soundness of the executable checker.** -/
theorem ntruEq_of_checkNtru (n : ℕ) (q : ℤ) (f g F G : List ℤ)
    (h : checkNtru n q f g F G = true) :
    NtruEq q (toTowerRing n f) (toTowerRing n g) (toTowerRing n F) (toTowerRing n G) := by
  simp only [checkNtru, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hF⟩, hG⟩, heq⟩ := h
  unfold NtruEq
  rw [← toTowerRing_mul n G hG, ← toTowerRing_mul n F hF,
    ← toTowerRing_sub n _ _ (by simp [hF, hG]), heq, toTowerRing_const]

end FnDsa.Coeffs
