/-
  T4. Executable tests (testing, not proof): 20 random small (f, g) pairs with a solution
  for each of n = 2, 4, 8, 16 coefficients. Each output is checked with `checkNtru`, and
  the run fails (`#guard`) if any check fails. Results are also printed as JSON lines for
  the independent Python reference `scripts/ntru_ref.py`.
-/
import FnDsaVerif.Exec

open FnDsa.Coeffs

namespace ExecTests

def q : ℤ := 12289

/-- No size reduction (multiplier 0): correctness does not depend on it. -/
def red0 : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ := fun _ _ _ _ => []

/-- Deterministic LCG. -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `m` small coefficients in `[-3, 3]` and the next seed. -/
def randList (m s : ℕ) : List ℤ × ℕ := Id.run do
  let mut s := s
  let mut l : Array ℤ := #[]
  for _ in [0:m] do
    s := lcg s
    l := l.push (((s >>> 33) % 7 : ℕ) - 3 : ℤ)
  return (l.toList, s)

/-- Iterated norm down to one coefficient. -/
def bottomL : ℕ → List ℤ → List ℤ
  | 0, l => l
  | n + 1, l => bottomL n (normL l)

structure Case where
  logn : ℕ
  f : List ℤ
  g : List ℤ
  F : List ℤ
  G : List ℤ
  ok : Bool

/-- Collect `want` solvable random pairs at level `logn` (trying at most 2000). -/
def collect (logn want : ℕ) (seed : ℕ) : List Case × ℕ := Id.run do
  let mut s := seed
  let mut out : Array Case := #[]
  let mut tries := 0
  while out.size < want && tries < 2000 do
    tries := tries + 1
    let (f, s1) := randList (2 ^ logn) s
    let (g, s2) := randList (2 ^ logn) s1
    s := s2
    match solveL q red0 logn f g with
    | none => pure ()
    | some (F, G) => out := out.push ⟨logn, f, g, F, G, checkNtru logn q f g F G⟩
  return (out.toList, tries)

def showL (l : List ℤ) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"

def allCases : List (List Case × ℕ) := [1, 2, 3, 4].map fun logn => collect logn 20 (logn * 7919)

#guard allCases.all fun (cs, _) => cs.length == 20
#guard allCases.all fun (cs, _) => cs.all (·.ok)

#eval show IO Unit from do
  for (cs, tries) in allCases do
    let n := 2 ^ (cs.head?.map (·.logn) |>.getD 0)
    IO.println s!"# n = {n}: {cs.length} solved, {cs.filter (·.ok) |>.length} pass checkNtru, {tries} random pairs tried"
  for (cs, _) in allCases do
    for c in cs do
      IO.println s!"\{\"logn\":{c.logn},\"f\":{showL c.f},\"g\":{showL c.g},\"F\":{showL c.F},\"G\":{showL c.G},\"resf\":{showL (bottomL c.logn c.f)},\"resg\":{showL (bottomL c.logn c.g)}}"

end ExecTests
