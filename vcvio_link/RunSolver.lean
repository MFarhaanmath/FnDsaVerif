/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import LatticeCrypto.Falcon.Concrete.NTRUSolver

/-!
# Harness running VCVio's `solve_NTRU`

Harness for the VCVio link (run inside VCVio's environment, which is read-only here):
cd vendor/VCV-io && lake env lean ../../vcvio_link/RunSolver.lean
Samples Falcon-style (f, g), runs VCVio's executable `solve_NTRU`, and prints every
result as a JSON line. `scripts/vcvio_to_lean.py` turns them into `test/VCVioOutputs.lean`,
where our *proved* checker `FnDsa.Coeffs.checkNtru` certifies each output.
-/

open Falcon.Concrete.NTRUSolver

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Irwin–Hall approximation of a centred Gaussian of std. dev. ≈ `2·sqrt(a(a+1)/3)`. -/
def sampleCoeff (a s : Nat) : Int × Nat := Id.run do
  let mut s := s
  let mut acc : Int := 0
  for _ in [0:12] do
    s := lcg s
    acc := acc + (((s >>> 33) % (2 * a + 1) : Nat) : Int) - a
  return (max (-127) (min 127 acc), s)

def samplePoly (n a s : Nat) : Array Int8 × Nat := Id.run do
  let mut s := s
  let mut out : Array Int8 := #[]
  for _ in [0:n] do
    let (c, s') := sampleCoeff a s
    s := s'
    out := out.push (Int8.ofInt c)
  return (out, s)

/-- Half-width `a` with `4a(a+1) ≈ σ² = 1.17² · 12289 / (2n)`. -/
def halfWidth (n : Nat) : Nat := Id.run do
  -- Irwin–Hall over 12 uniforms on [-a, a] has variance 4a(a+1); target σ²/4.
  let target := (13689 * 12289) / (80000 * n)
  let mut a := 1
  while (a + 1) * (a + 2) ≤ target do a := a + 1
  return a

def showA (a : Array Int8) : String := "[" ++ ",".intercalate (a.toList.map (toString ·.toInt)) ++ "]"

def runAll (lognMax tries : Nat) : IO Unit := do
  for logn in [2:lognMax + 1] do
    let n := 2 ^ logn
    let a := halfWidth n
    let mut s := 1000 + logn
    let mut ok := 0
    for _ in [0:tries] do
      let (f, s1) := samplePoly n a s
      let (g, s2) := samplePoly n a s1
      s := s2
      match solve_NTRU logn f g with
      | none => pure ()
      | some (F, G) =>
        ok := ok + 1
        IO.println s!"\{\"logn\":{logn},\"f\":{showA f},\"g\":{showA g},\"F\":{showA F},\"G\":{showA G}}"
    IO.println s!"# logn={logn} n={n} halfwidth={a}: {ok}/{tries} solved by VCVio solve_NTRU"

#eval runAll 10 40
