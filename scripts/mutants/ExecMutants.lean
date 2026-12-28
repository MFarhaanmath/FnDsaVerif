/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.SolveList

/-!
# Planted-bug mutants of the executable solver

The planted bugs of `scripts/mutants/make_proof_mutants.py`, in the executable solver
`solveList`, run on the T4 random inputs with reduction `k = 0` and with a nonzero scalar
reduction.
A mutant is *caught* if some output fails `checkNtru`.
-/

open FnDsa.Coeffs

namespace ExecMutants

def q : ℤ := 12289

inductive Mut | none | sigmaSign | normPlus | liftNoSigma | swapFG | kOnlyF
  deriving Repr, BEq

def sigmaM (m : Mut) (l : List ℤ) : List ℤ := if m == .sigmaSign then l else conjList l

def normM (m : Mut) (l : List ℤ) : List ℤ :=
  if m == .normPlus then add (mul (evens l) (evens l)) (mulX (mul (odds l) (odds l)))
  else normList l

def solveM (m : Mut) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) :
    ℕ → List ℤ → List ℤ → Option (List ℤ × List ℤ)
  | 0, f, g => baseSolveList q f g
  | n + 1, f, g =>
    match solveM m red n (normM m f) (normM m g) with
    | none => none
    | some (F', G') =>
      let F := mul (embedList F') (if m == .liftNoSigma then g else sigmaM m g)
      let G := mul (embedList G') (if m == .liftNoSigma then f else sigmaM m f)
      let k := red f g F G
      if m == .swapFG then some (sub G (mul k g), sub F (mul k f))
      else if m == .kOnlyF then some (sub F (mul k f), G)
      else some (sub F (mul k f), sub G (mul k g))

def red0 : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ := fun _ _ _ _ => []

/-- Nonzero scalar reduction `k = round(⟨F,f⟩+⟨G,g⟩ / (⟨f,f⟩+⟨g,g⟩))` (as a constant). -/
def redScalar (f g F G : List ℤ) : List ℤ :=
  let dot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
  let num := dot F f + dot G g
  let den := dot f f + dot g g
  if den == 0 then [] else [(2 * num + den) / (2 * den)]

def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randList (m s : ℕ) : List ℤ × ℕ := Id.run do
  let mut s := s
  let mut l : Array ℤ := #[]
  for _ in [0:m] do
    s := lcg s
    l := l.push (((s >>> 33) % 7 : ℕ) - 3 : ℤ)
  return (l.toList, s)

/-- (solved, failing checkNtru) over 30 random pairs at each logn ∈ {1,2,3,4}. -/
def score (m : Mut) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) : ℕ × ℕ := Id.run do
  let mut solved := 0
  let mut bad := 0
  for logn in [1:5] do
    let mut s := logn * 7919
    for _ in [0:30] do
      let (f, s1) := randList (2 ^ logn) s
      let (g, s2) := randList (2 ^ logn) s1
      s := s2
      match solveM m red logn f g with
      | none => pure ()
      | some (F, G) =>
        solved := solved + 1
        if !checkNtru logn q f g F G then bad := bad + 1
  return (solved, bad)

def muts : List (String × Mut) :=
  [("M0_original", .none), ("M1_sigma_sign", .sigmaSign), ("M2_norm_plus", .normPlus),
   ("M3_lift_no_sigma", .liftNoSigma), ("M4_swap_FG", .swapFG), ("M5_k_only_F", .kOnlyF)]

#eval show IO Unit from do
  for (name, m) in muts do
    let (s0, b0) := score m red0
    let (s1, b1) := score m redScalar
    IO.println s!"EXEC {name} k=0: {b0}/{s0} outputs fail checkNtru | k=scalar: {b1}/{s1} fail"

-- sanity: the unmutated copy agrees with `solveList` (so the mutants differ only by the bug)
#guard (List.range 4).all fun i =>
  let (f, s) := randList 8 (i + 1); let (g, _) := randList 8 s
  solveM .none redScalar 3 f g == solveList q redScalar 3 f g

end ExecMutants
