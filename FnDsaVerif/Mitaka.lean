/-
  T7 (draft). Mitaka key generation reuses Falcon's NTRUSolve unchanged.

  Mitaka (Espitau, Fouque, Gérard, Rossi, Takahashi, Tibouchi, Wallet, Yu; Eurocrypt 2022)
  changes Falcon in three places:
    1. the distribution of the short pair (f, g)                 — keygen *input*,
    2. a quality test on (f, g) (bound α on the Gram–Schmidt norm) — keygen *filter*,
    3. the signing sampler (hybrid sampler instead of fast Fourier) — not keygen.
  The trapdoor completion (F, G) with f·G - g·F = q is the same NTRUSolve on the same
  tower ℤ[X]/(X^(2^k)+1). So the correctness statement is literally `falconSolve_correct`:
  nothing below re-proves anything; every theorem is a one-line reuse.

  Shared with Falcon (reused unchanged, counted in REPORT.md):
    `NtruEq`, `TowerLevel`, `solve`, `reduce_preserves`, `base_case`, `lift_preserves`,
    `solve_correct`, `Tower.level` (with `hN`), `baseSolver`, `baseSolver_correct`,
    `falconSolve`, `falconSolve_correct`, `falconSolve_isSome_iff`, `falconSolve_exists`,
    and the executable side `solveL`, `solveL_correct`, `checkNtru`, `checkNtru_sound`.
  Mitaka-specific (only *named* here; sampling and the α test are out of scope):
    `MitakaParams`, `mitakaKeyGenCore`.
-/
import FnDsaVerif.Concrete
import FnDsaVerif.Exec

namespace FnDsa.Mitaka

open FnDsa.Tower

/-- Mitaka parameters relevant to key generation (the sampler is abstracted away). -/
structure MitakaParams where
  /-- log₂ of the ring degree. Only the power-of-two parameter sets are covered; Mitaka's
  intermediate (non-power-of-two) cyclotomic sets need a different tower (out of scope). -/
  logn : ℕ
  /-- the modulus (12289 in the power-of-two parameter sets) -/
  q : ℤ
  /-- the quality bound α on the Gram–Schmidt norm of the basis -/
  α : ℚ

/-- The deterministic core of Mitaka keygen: given (f, g) that already passed the quality
test, complete them with Falcon's NTRUSolve (any reduction multipliers). -/
noncomputable def mitakaKeyGenCore (P : MitakaParams)
    (red : ∀ k, R k → R k → R k → R k → R k) (f g : R P.logn) : Option (R P.logn × R P.logn) :=
  falconSolve P.q red P.logn f g

/-- Mitaka's trapdoor completion is correct — by `falconSolve_correct`, unchanged. -/
theorem mitakaKeyGenCore_correct (P : MitakaParams) (red : ∀ k, R k → R k → R k → R k → R k)
    (f g F G : R P.logn) (h : mitakaKeyGenCore P red f g = some (F, G)) :
    f * G - g * F = (P.q : R P.logn) :=
  falconSolve_correct P.q red P.logn f g F G h

/-- … and succeeds exactly when the resultants are coprime — `falconSolve_isSome_iff`. -/
theorem mitakaKeyGenCore_isSome_iff (P : MitakaParams)
    (red : ∀ k, R k → R k → R k → R k → R k) (f g : R P.logn) :
    (mitakaKeyGenCore P red f g).isSome ↔ Int.gcd (bottom P.logn f) (bottom P.logn g) = 1 :=
  falconSolve_isSome_iff P.q red P.logn f g

/-- Executable Mitaka completion: the same proved executable solver. -/
def mitakaKeyGenCoreL (logn : ℕ) (q : ℤ) (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ)
    (f g : List ℤ) : Option (List ℤ × List ℤ) :=
  FnDsa.Coeffs.solveL q red logn f g

theorem mitakaKeyGenCoreL_correct (logn : ℕ) (q : ℤ)
    (red : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ) (f g F G : List ℤ)
    (hf : f.length = 2 ^ logn) (hg : g.length = 2 ^ logn)
    (h : mitakaKeyGenCoreL logn q red f g = some (F, G)) :
    NtruEq q (FnDsa.Coeffs.toR logn f) (FnDsa.Coeffs.toR logn g)
      (FnDsa.Coeffs.toR logn F) (FnDsa.Coeffs.toR logn G) :=
  FnDsa.Coeffs.solveL_correct q red logn f g F G hf hg h

end FnDsa.Mitaka
