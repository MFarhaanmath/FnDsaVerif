/-
  A *verified* executable checker for the NTRU equation on coefficient lists.

  Polynomials of `R n = ℤ[X]/(X^(2^n)+1)` are given by their `2^n` integer coefficients
  (lowest degree first). `toR n l` is the element they denote. The negacyclic product
  `mul` is executable, and `toR_mul` proves it is multiplication in `R n`.

  `checkNtru_sound` : if `checkNtru n q f g F G = true` then `f*G - g*F = q` holds in `R n`
  for the denoted elements. This is the bridge from any executable NTRU solver (our own in
  `Exec.lean`, or VCVio's `Falcon.Concrete.NTRUSolver.solve_NTRU`) to the proved spec.
-/
import FnDsaVerif.Tower

namespace FnDsa.Coeffs

open FnDsa.Tower

/-- The element of `R n` with coefficient list `l` (lowest degree first). -/
noncomputable def toR (n : ℕ) : List ℤ → R n
  | [] => 0
  | c :: cs => (c : R n) + x n * toR n cs

/-! ### Executable negacyclic arithmetic -/

/-- Coefficientwise sum. -/
def add (l l' : List ℤ) : List ℤ := List.zipWith (· + ·) l l'

/-- Coefficientwise difference. -/
def sub (l l' : List ℤ) : List ℤ := List.zipWith (· - ·) l l'

/-- Scalar multiple. -/
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- Multiplication by `X` modulo `X^N + 1` (`N` = the length): rotate, negating the top
coefficient. -/
def mulX (l : List ℤ) : List ℤ :=
  match l.reverse with
  | [] => []
  | a :: r => -a :: r.reverse

/-- Negacyclic product (schoolbook, Horner in the first argument); the result has the
length of the second argument. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], b => List.replicate b.length 0
  | a :: as, b => add (smul a b) (mulX (mul as b))

/-- The constant polynomial `c` with `N` coefficients. -/
def const (N : ℕ) (c : ℤ) : List ℤ := c :: List.replicate (N - 1) 0

/-- **Executable NTRU check**: all four lists have `2^n` coefficients and
`f*G - g*F = q` holds coefficientwise modulo `X^(2^n)+1`. -/
def checkNtru (n : ℕ) (q : ℤ) (f g F G : List ℤ) : Bool :=
  f.length == 2 ^ n && g.length == 2 ^ n && F.length == 2 ^ n && G.length == 2 ^ n &&
    sub (mul f G) (mul g F) == const (2 ^ n) q

/-! ### Lengths -/

@[simp] theorem length_add (l l' : List ℤ) : (add l l').length = min l.length l'.length := by
  simp [add]

@[simp] theorem length_sub (l l' : List ℤ) : (sub l l').length = min l.length l'.length := by
  simp [sub]

@[simp] theorem length_smul (c : ℤ) (l : List ℤ) : (smul c l).length = l.length := by
  simp [smul]

@[simp] theorem length_mulX (l : List ℤ) : (mulX l).length = l.length := by
  unfold mulX
  split
  · rename_i h; rw [List.reverse_eq_nil_iff] at h; simp [h]
  · rename_i a r h
    have := congrArg List.length h
    simp only [List.length_reverse, List.length_cons] at this
    simp [this]

@[simp] theorem length_mul (a b : List ℤ) : (mul a b).length = b.length := by
  induction a with
  | nil => simp [mul]
  | cons c as ih => simp [mul, ih]

/-! ### Soundness of the arithmetic -/

theorem toR_append (n : ℕ) (l l' : List ℤ) :
    toR n (l ++ l') = toR n l + x n ^ l.length * toR n l' := by
  induction l with
  | nil => simp [toR]
  | cons c cs ih => simp only [List.cons_append, toR, ih, List.length_cons]; ring

theorem toR_add (n : ℕ) : ∀ (l l' : List ℤ), l.length = l'.length →
    toR n (add l l') = toR n l + toR n l'
  | [], [], _ => by simp [add, toR]
  | c :: cs, c' :: cs', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := toR_add n cs cs' h
    simp only [add, List.zipWith_cons_cons, toR] at ih ⊢
    rw [ih]; push_cast; ring

theorem toR_sub (n : ℕ) : ∀ (l l' : List ℤ), l.length = l'.length →
    toR n (sub l l') = toR n l - toR n l'
  | [], [], _ => by simp [sub, toR]
  | c :: cs, c' :: cs', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := toR_sub n cs cs' h
    simp only [sub, List.zipWith_cons_cons, toR] at ih ⊢
    rw [ih]; push_cast; ring

theorem toR_smul (n : ℕ) (c : ℤ) : ∀ l : List ℤ, toR n (smul c l) = c * toR n l
  | [] => by simp [smul, toR]
  | d :: ds => by
    have ih := toR_smul n c ds
    simp only [smul, List.map_cons, toR] at ih ⊢
    rw [ih]; push_cast; ring

theorem toR_replicate_zero (n m : ℕ) : toR n (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [toR]
  | succ m ih => simp [List.replicate_succ, toR, ih]

theorem toR_mulX (n : ℕ) (l : List ℤ) (hl : l.length = 2 ^ n) :
    toR n (mulX l) = x n * toR n l := by
  unfold mulX
  split
  · rename_i h
    rw [List.reverse_eq_nil_iff] at h
    subst h
    exact absurd hl (Nat.two_pow_pos n).ne
  · rename_i a r h
    have hl' : l = r.reverse ++ [a] := by
      rw [← List.reverse_reverse l, h, List.reverse_cons]
    have hlen : r.reverse.length + 1 = 2 ^ n := by
      rw [hl'] at hl; simpa using hl
    have hx : x n ^ (r.reverse.length + 1) = -1 := by rw [hlen]; exact x_pow n
    rw [hl', toR_append]
    simp only [toR, mul_zero, add_zero]
    push_cast
    linear_combination (-(a : R n)) * hx

theorem toR_mul (n : ℕ) (b : List ℤ) (hb : b.length = 2 ^ n) :
    ∀ a : List ℤ, toR n (mul a b) = toR n a * toR n b
  | [] => by simp [mul, toR, toR_replicate_zero]
  | c :: cs => by
    rw [mul, toR_add, toR_smul, toR_mulX, toR_mul n b hb cs, toR]
    · ring
    all_goals simp [hb]

theorem toR_const (n N : ℕ) (c : ℤ) : toR n (const N c) = c := by
  simp [const, toR, toR_replicate_zero]

/-- **Soundness of the executable checker.** -/
theorem checkNtru_sound (n : ℕ) (q : ℤ) (f g F G : List ℤ)
    (h : checkNtru n q f g F G = true) :
    NtruEq q (toR n f) (toR n g) (toR n F) (toR n G) := by
  simp only [checkNtru, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hF⟩, hG⟩, heq⟩ := h
  unfold NtruEq
  rw [← toR_mul n G hG, ← toR_mul n F hF, ← toR_sub n _ _ (by simp [hF, hG]), heq, toR_const]

end FnDsa.Coeffs
