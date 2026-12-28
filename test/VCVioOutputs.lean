/-
Copyright (c) 2026 Farhaan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farhaan
-/
import FnDsaVerif.Coeffs
import Lean.Data.Json

/-!
# Certifying VCVio's solver outputs

The VCVio link, execution side. Reads `logs/vcvio_outputs.jsonl`: outputs of VCVio's
executable `Falcon.Concrete.NTRUSolver.solve_NTRU` (vendor/VCV-io, produced by
`vcvio_link/RunSolver.lean`). Every output is certified by our *proved* checker:
`ntruEq_of_checkNtru` turns `checkNtru n 12289 f g F G = true` into
`NtruEq 12289 (toTowerRing n f) (toTowerRing n g) (toTowerRing n F) (toTowerRing n G)` in `ℤ[X]/(X^(2^n)+1)`.
Fails (throws) if any output is rejected. Trusted glue: the JSON parsing below.
-/

open Lean FnDsa.Coeffs

namespace VCVioOutputs

def loadCases (path : System.FilePath) :
    IO (Array (ℕ × List ℤ × List ℤ × List ℤ × List ℤ)) := do
  let txt ← IO.FS.readFile path
  let mut out := #[]
  for line in txt.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.startsWith "{" do continue
    let j ← IO.ofExcept (Json.parse line)
    let get (k : String) : IO (List ℤ) := IO.ofExcept (j.getObjValAs? (List ℤ) k)
    let logn ← IO.ofExcept (j.getObjValAs? ℕ "logn")
    out := out.push (logn, ← get "f", ← get "g", ← get "F", ← get "G")
  return out

#eval show IO Unit from do
  let cs ← loadCases "logs/vcvio_outputs.jsonl"
  let mut ok := 0
  for (logn, f, g, F, G) in cs do
    if checkNtru logn 12289 f g F G then ok := ok + 1
    else throw (IO.userError s!"VCVio output REJECTED by checkNtru at logn = {logn}")
  for logn in (cs.map (·.1)).toList.eraseDups do
    IO.println s!"# logn = {logn}: {(cs.filter (·.1 == logn)).size} VCVio outputs certified"
  IO.println s!"# VCVio outputs certified by checkNtru: {ok}/{cs.size}"

end VCVioOutputs
