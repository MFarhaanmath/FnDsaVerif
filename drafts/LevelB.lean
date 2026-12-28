/-
  DRAFT — Level-B statements, layers 1 (integer) and 3 (NTT), against VCVio's actual
  definitions (Verified-zkEVM/VCV-io f245a81, LatticeCrypto/Falcon/Concrete).

  STATUS: NOT FROZEN. Every theorem is `:= sorry` on purpose. Awaiting Farhaan's review.
  This file is outside the FnDsaVerif library and outside the auditor's scan; it is
  elaborated in VCVio's environment:
      cd vendor/VCV-io && lake env lean ../../drafts/LevelB.lean
  Each statement has an executable counterpart in drafts/LevelBCheck.lean, run on random
  inputs before review (counterexample finder).

  Scope: `BigInt31.lean` (zint_* on 31-bit limbs) and `SmallPrimeNTT.lean` (mp_* over the
  RNS primes). Not VCVio's `NTT.lean`: that NTT is mod 12289, is used by signing, and
  already has proofs (`ntt_negacyclicMul`); the solver never calls it.
-/
import LatticeCrypto.Falcon.Concrete.BigInt31
import LatticeCrypto.Falcon.Concrete.SmallPrimeNTT
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace FnDsa.LevelB
open Falcon.Concrete

/-! ## Semantic models (definitions, to be reviewed with the statements) -/

/-- Unsigned value of the `len` limbs at `off, off + stride, …` (little-endian, base 2^31).
Reads out of range give 0, exactly as `BigInt31.getLimb`. -/
def limbVal (a : Array UInt32) (off stride len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, (BigInt31.getLimb a off stride i).toNat * 2 ^ (31 * i)

/-- Every limb is a 31-bit word. -/
def LimbsOK (a : Array UInt32) (off stride len : ℕ) : Prop :=
  ∀ i < len, (BigInt31.getLimb a off stride i).toNat < 2 ^ 31

/-- Signed value: two's complement on `31 * len` bits (sign = bit 30 of the top limb). -/
def limbSigned (a : Array UInt32) (off stride len : ℕ) : ℤ :=
  (limbVal a off stride len : ℤ) -
    if 2 ^ (31 * len - 1) ≤ limbVal a off stride len ∧ 0 < len then 2 ^ (31 * len) else 0

/-- Write positions of a strided integer: limbs `0 … len` (the carry limb included). -/
def Touched (off stride len idx : ℕ) : Prop := ∃ i ≤ len, idx = off + i * stride

/-- The constraints `SmallPrimeNTT.lean` states for its primes, plus the Montgomery
constant: `p` prime, `(4/3)·2^30 < p < 2^31`, `p·p0i ≡ -1 (mod 2^32)`. -/
structure GoodPrime (p p0i : UInt32) : Prop where
  prime : p.toNat.Prime
  lo : 4 * 2 ^ 30 < 3 * p.toNat
  hi : p.toNat < 2 ^ 31
  ninv : (p.toNat * p0i.toNat + 1) % 2 ^ 32 = 0

/-- A residue word read in `ZMod p`. -/
abbrev zm (p : UInt32) (x : UInt32) : ZMod p.toNat := (x.toNat : ZMod p.toNat)

/-- Decode a Montgomery-form word: `x · R⁻¹` with `R = 2^32`. -/
noncomputable def fromMont (p : UInt32) (x : UInt32) : ZMod p.toNat :=
  zm p x * ((2 : ZMod p.toNat) ^ 32)⁻¹

/-- A `PRIMES` entry is usable for the NTT: good prime, `R2 = 2^64 mod p`, `g` a primitive
2048-th root of unity (Montgomery form), `ig = g⁻¹` (Montgomery form). -/
structure GoodNTTPrime (pr : SmallPrimeNTT.SmallPrime) : Prop where
  good : GoodPrime pr.p pr.p0i
  r2 : pr.R2.toNat = 2 ^ 64 % pr.p.toNat
  g_lt : pr.g.toNat < pr.p.toNat
  ig_lt : pr.ig.toNat < pr.p.toNat
  g_order : orderOf (fromMont pr.p pr.g) = 2048
  ig_inv : fromMont pr.p pr.g * fromMont pr.p pr.ig = 1

/-- Bit reversal of the low `logn` bits (same as VCVio's private `NTT.bitRevN`). -/
def brv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i => 2 * brv m i + i / 2 ^ m % 2

/-- Evaluation point `i` of `mp_NTT` at degree `2^logn`: `γ^(2·brv(i)+1)`, where
`γ = g^(2^(10-logn))` is a primitive `2^(logn+1)`-th root of unity. -/
noncomputable def nttPoint (pr : SmallPrimeNTT.SmallPrime) (logn i : ℕ) : ZMod pr.p.toNat :=
  (fromMont pr.p pr.g ^ 2 ^ (10 - logn)) ^ (2 * brv logn i + 1)

/-- Coefficient `k` of the negacyclic product in `ZMod p[X]/(X^n + 1)`. -/
def negaMulCoeff {M : Type*} [CommRing M] (n : ℕ) (a b : ℕ → M) (k : ℕ) : M :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i + j = k then a i * b j else if i + j = k + n then -(a i * b j) else 0

/-- All of the first `n` words are canonical residues mod `p`. -/
def Canon (p : UInt32) (a : Array UInt32) (n : ℕ) : Prop := ∀ i < n, (a.getD i 0).toNat < p.toNat

/-! ## Layer 1a — word arithmetic mod p (`BigInt31.mp_*`; identical copies in `SmallPrimeNTT`) -/

theorem bi_mp_add_spec {p p0i a b : UInt32} (hp : GoodPrime p p0i)
    (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    (BigInt31.mp_add a b p).toNat < p.toNat ∧ zm p (BigInt31.mp_add a b p) = zm p a + zm p b := by
  sorry

theorem bi_mp_sub_spec {p p0i a b : UInt32} (hp : GoodPrime p p0i)
    (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    (BigInt31.mp_sub a b p).toNat < p.toNat ∧ zm p (BigInt31.mp_sub a b p) = zm p a - zm p b := by
  sorry

theorem bi_mp_half_spec {p p0i a : UInt32} (hp : GoodPrime p p0i) (ha : a.toNat < p.toNat) :
    (BigInt31.mp_half a p).toNat < p.toNat ∧ 2 * zm p (BigInt31.mp_half a p) = zm p a := by
  sorry

/-- Montgomery multiplication: result `· 2^32 = a · b` in `ZMod p`. -/
theorem bi_mp_mmul_spec {p p0i a b : UInt32} (hp : GoodPrime p p0i)
    (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    (BigInt31.mp_mmul a b p p0i).toNat < p.toNat ∧
      zm p (BigInt31.mp_mmul a b p p0i) * 2 ^ 32 = zm p a * zm p b := by
  sorry

theorem sp_mp_montymul_spec {p p0i a b : UInt32} (hp : GoodPrime p p0i)
    (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    (SmallPrimeNTT.mp_montymul a b p p0i).toNat < p.toNat ∧
      zm p (SmallPrimeNTT.mp_montymul a b p p0i) * 2 ^ 32 = zm p a * zm p b := by
  sorry

/-! ## Layer 1b — big integers (`BigInt31.zint_*`) -/

/-- `zint_add`: exact sum with carry out, limbs stay 31-bit, nothing past `len` changes. -/
theorem zint_add_spec (a b : Array UInt32) (len : ℕ) (hla : len ≤ a.size)
    (ha : LimbsOK a 0 1 len) (hb : LimbsOK b 0 1 len) :
    let r := BigInt31.zint_add a b len
    limbVal r.1 0 1 len + r.2.toNat * 2 ^ (31 * len) = limbVal a 0 1 len + limbVal b 0 1 len ∧
      r.2.toNat ≤ 1 ∧ LimbsOK r.1 0 1 len ∧ r.1.size = a.size ∧
      ∀ i, len ≤ i → r.1[i]? = a[i]? := by
  sorry

/-- `zint_sub`: exact difference with borrow out. -/
theorem zint_sub_spec (a b : Array UInt32) (len : ℕ) (hla : len ≤ a.size)
    (ha : LimbsOK a 0 1 len) (hb : LimbsOK b 0 1 len) :
    let r := BigInt31.zint_sub a b len
    (limbVal r.1 0 1 len : ℤ) - r.2.toNat * 2 ^ (31 * len) =
        (limbVal a 0 1 len : ℤ) - limbVal b 0 1 len ∧
      r.2.toNat ≤ 1 ∧ LimbsOK r.1 0 1 len ∧ r.1.size = a.size ∧
      ∀ i, len ≤ i → r.1[i]? = a[i]? := by
  sorry

/-- `zint_mul_small`: multiplication by a 31-bit word, carry out is the high word. -/
theorem zint_mul_small_spec (m : Array UInt32) (len : ℕ) (x : UInt32) (hlm : len ≤ m.size)
    (hm : LimbsOK m 0 1 len) (hx : x.toNat < 2 ^ 31) :
    let r := BigInt31.zint_mul_small m len x
    limbVal r.1 0 1 len + r.2.toNat * 2 ^ (31 * len) = limbVal m 0 1 len * x.toNat ∧
      r.2.toNat < 2 ^ 31 ∧ LimbsOK r.1 0 1 len ∧ r.1.size = m.size ∧
      ∀ i, len ≤ i → r.1[i]? = m[i]? := by
  sorry

/-- `zint_add_mul_small` (strided `x`): `x + y·s` exactly, on `len + 1` limbs of `x`
(the carry is written to limb `len`, whose old content is ignored). Frame: positions that
are not limbs `0 … len` of `x` are unchanged. -/
theorem zint_add_mul_small_spec (x : Array UInt32) (len xoff xstride : ℕ) (y : Array UInt32)
    (s : UInt32) (hstride : 0 < xstride) (hbound : xoff + len * xstride < x.size)
    (hly : len ≤ y.size) (hx : LimbsOK x xoff xstride len) (hy : LimbsOK y 0 1 len)
    (hs : s.toNat < 2 ^ 31) :
    let r := BigInt31.zint_add_mul_small x len xoff xstride y s
    limbVal r xoff xstride (len + 1) = limbVal x xoff xstride len + limbVal y 0 1 len * s.toNat ∧
      LimbsOK r xoff xstride (len + 1) ∧ r.size = x.size ∧
      ∀ idx, ¬ Touched xoff xstride len idx → r[idx]? = x[idx]? := by
  sorry

/-- `zint_mod_small_unsigned`: the unsigned value reduced mod a small prime. Read-only, so
no bounds hypothesis (out-of-range limbs read as 0 on both sides). -/
theorem zint_mod_small_unsigned_spec (d : Array UInt32) (len off stride : ℕ)
    (p p0i R2 : UInt32) (hp : GoodPrime p p0i) (hR2 : R2.toNat = 2 ^ 64 % p.toNat)
    (hd : LimbsOK d off stride len) :
    (BigInt31.zint_mod_small_unsigned d len off stride p p0i R2).toNat =
      limbVal d off stride len % p.toNat := by
  sorry

/-- `zint_negate`: `ctl = 0` keeps, `ctl = 0xFFFFFFFF` negates modulo `2^(31·len)`. -/
theorem zint_negate_spec (a : Array UInt32) (len : ℕ) (ctl : UInt32) (hla : len ≤ a.size)
    (ha : LimbsOK a 0 1 len) (hctl : ctl = 0 ∨ ctl = 0xFFFFFFFF) :
    let r := BigInt31.zint_negate a len ctl
    limbVal r 0 1 len =
        (if ctl = 0 then limbVal a 0 1 len
         else (2 ^ (31 * len) - limbVal a 0 1 len) % 2 ^ (31 * len)) ∧
      LimbsOK r 0 1 len ∧ r.size = a.size ∧ ∀ i, len ≤ i → r[i]? = a[i]? := by
  sorry

/-- `zint_norm_zero`: for `0 ≤ x < m`, the result read as a signed integer is the
representative of `x mod m` in `(-m/2, m/2]`. -/
theorem zint_norm_zero_spec (x : Array UInt32) (len xoff xstride : ℕ) (m : Array UInt32)
    (hstride : 0 < xstride) (hbound : len = 0 ∨ xoff + (len - 1) * xstride < x.size)
    (hlm : len ≤ m.size) (hx : LimbsOK x xoff xstride len) (hm : LimbsOK m 0 1 len)
    (hxm : limbVal x xoff xstride len < limbVal m 0 1 len) :
    let r := BigInt31.zint_norm_zero x len xoff xstride m
    limbSigned r xoff xstride len =
        (if limbVal m 0 1 len < 2 * limbVal x xoff xstride len
         then (limbVal x xoff xstride len : ℤ) - limbVal m 0 1 len
         else limbVal x xoff xstride len) ∧
      LimbsOK r xoff xstride len ∧ r.size = x.size ∧
      ∀ idx, ¬ Touched xoff xstride len idx → r[idx]? = x[idx]? := by
  sorry

/-! ## Layer 3 — NTT over the RNS primes (`SmallPrimeNTT.mp_*`) -/

/-- The constant table is usable: every one of the 308 `PRIMES` entries satisfies the
invariants the docstrings claim. (A decidable fact about literals; proof route: `norm_num`
primality + `decide` on the rest, NOT `native_decide`.) -/
theorem PRIMES_good : ∀ i (h : i < SmallPrimeNTT.PRIMES.size),
    GoodNTTPrime (SmallPrimeNTT.PRIMES[i]'h) := by
  sorry

/-- `mp_set`: a signed word `|v| < p` enters `[0, p)` with the right residue. -/
theorem mp_set_spec {p p0i : UInt32} (v : Int32) (hp : GoodPrime p p0i)
    (hv : v.toInt.natAbs < p.toNat) :
    (SmallPrimeNTT.mp_set v p).toNat < p.toNat ∧
      zm p (SmallPrimeNTT.mp_set v p) = (v.toInt : ZMod p.toNat) := by
  sorry

/-- `mp_norm`: the centred representative, in `[-(p-1)/2, (p-1)/2]`. -/
theorem mp_norm_spec {p p0i x : UInt32} (hp : GoodPrime p p0i) (hx : x.toNat < p.toNat) :
    ((SmallPrimeNTT.mp_norm x p).toInt : ZMod p.toNat) = zm p x ∧
      2 * (SmallPrimeNTT.mp_norm x p).toInt.natAbs < p.toNat := by
  sorry

/-- The forward twiddle tables of `mp_mkgm` and `mp_mkgmigm` agree. -/
theorem mp_mkgmigm_fst (logn : ℕ) (pr : SmallPrimeNTT.SmallPrime) :
    (SmallPrimeNTT.mp_mkgmigm logn pr.g pr.ig pr.p pr.p0i).1 =
      SmallPrimeNTT.mp_mkgm logn pr.g pr.p pr.p0i := by
  sorry

/-- **Forward NTT = evaluation.** On canonical input of length `2^logn`, entry `i` of
`mp_NTT` is the input polynomial evaluated at `nttPoint pr logn i` (plain, not Montgomery,
domain: the Montgomery factors of the twiddles cancel). Output canonical, same size. -/
theorem mp_NTT_eval (pr : SmallPrimeNTT.SmallPrime) (hpr : GoodNTTPrime pr) (logn : ℕ)
    (hlogn : logn ≤ 10) (a : Array UInt32) (hsize : a.size = 2 ^ logn)
    (ha : Canon pr.p a (2 ^ logn)) :
    let ah := SmallPrimeNTT.mp_NTT logn a (SmallPrimeNTT.mp_mkgm logn pr.g pr.p pr.p0i)
      pr.p pr.p0i
    ah.size = 2 ^ logn ∧ Canon pr.p ah (2 ^ logn) ∧
      ∀ i < 2 ^ logn, zm pr.p (ah.getD i 0) =
        ∑ j ∈ Finset.range (2 ^ logn), zm pr.p (a.getD j 0) * nttPoint pr logn i ^ j := by
  sorry

/-- **Inverse NTT inverts.** `mp_iNTT ∘ mp_NTT = id` on canonical arrays of length `2^logn`
(exact array equality, so the output is canonical too). -/
theorem mp_iNTT_mp_NTT (pr : SmallPrimeNTT.SmallPrime) (hpr : GoodNTTPrime pr) (logn : ℕ)
    (hlogn : logn ≤ 10) (a : Array UInt32) (hsize : a.size = 2 ^ logn)
    (ha : Canon pr.p a (2 ^ logn)) :
    let t := SmallPrimeNTT.mp_mkgmigm logn pr.g pr.ig pr.p pr.p0i
    SmallPrimeNTT.mp_iNTT logn (SmallPrimeNTT.mp_NTT logn a t.1 pr.p pr.p0i) t.2
      pr.p pr.p0i = a := by
  sorry

/-- **NTT multiplication, as the solver uses it** (`NTRUSolver.lean` lines 186–190):
pointwise `mp_montymul (mp_montymul x y) R2` then `mp_iNTT` gives the negacyclic product
mod p. This is the statement layers 4–5 consume. -/
theorem mp_NTT_mul (pr : SmallPrimeNTT.SmallPrime) (hpr : GoodNTTPrime pr) (logn : ℕ)
    (hlogn : logn ≤ 10) (a b : Array UInt32) (ha_size : a.size = 2 ^ logn)
    (hb_size : b.size = 2 ^ logn) (ha : Canon pr.p a (2 ^ logn)) (hb : Canon pr.p b (2 ^ logn)) :
    let t := SmallPrimeNTT.mp_mkgmigm logn pr.g pr.ig pr.p pr.p0i
    let ah := SmallPrimeNTT.mp_NTT logn a t.1 pr.p pr.p0i
    let bh := SmallPrimeNTT.mp_NTT logn b t.1 pr.p pr.p0i
    let ch := Array.ofFn fun i : Fin (2 ^ logn) =>
      SmallPrimeNTT.mp_montymul
        (SmallPrimeNTT.mp_montymul (ah.getD i 0) (bh.getD i 0) pr.p pr.p0i) pr.R2 pr.p pr.p0i
    let c := SmallPrimeNTT.mp_iNTT logn ch t.2 pr.p pr.p0i
    Canon pr.p c (2 ^ logn) ∧ ∀ k < 2 ^ logn, zm pr.p (c.getD k 0) =
      negaMulCoeff (2 ^ logn) (fun j => zm pr.p (a.getD j 0)) (fun j => zm pr.p (b.getD j 0)) k := by
  sorry

end FnDsa.LevelB
