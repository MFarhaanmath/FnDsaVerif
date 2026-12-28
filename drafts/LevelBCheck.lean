/-
  Counterexample finder for drafts/LevelB.lean: each draft statement, as a Bool, evaluated on
  random inputs (and on the whole PRIMES table) using VCVio's own executable definitions.
      cd vendor/VCV-io && lake env lean ../../drafts/LevelBCheck.lean
  Output: one line per statement, `name: pass/total` and the first failing input if any.
  No Mathlib: residues are Nat mod p.
-/
import LatticeCrypto.Falcon.Concrete.BigInt31
import LatticeCrypto.Falcon.Concrete.SmallPrimeNTT

open Falcon.Concrete

namespace LevelBCheck

/-! ## Random stream (LCG, deterministic) -/
structure Rng where s : UInt64
def Rng.next (r : Rng) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)
def Rng.below (r : Rng) (n : Nat) : Nat × Rng := let (x, r) := r.next; (x % n, r)
def Rng.word31 (r : Rng) : Nat × Rng := let (a, r) := r.next; let (b, r) := r.next; ((a * 2^31 + b) % 2^31, r)
def Rng.arr31 (r : Rng) (n : Nat) : Array UInt32 × Rng := Id.run do
  let mut r := r; let mut a := #[]
  for _ in [:n] do let (x, r') := r.word31; r := r'; a := a.push x.toUInt32
  return (a, r)
def Rng.arrBelow (r : Rng) (n p : Nat) : Array UInt32 × Rng := Id.run do
  let mut r := r; let mut a := #[]
  for _ in [:n] do let (x, r') := r.next; let (y, r'') := r'.next; r := r''; a := a.push ((x * 2^31 + y) % p).toUInt32
  return (a, r)

/-! ## Semantic models (Nat versions of drafts/LevelB.lean) -/
def limbVal (a : Array UInt32) (off stride len : Nat) : Nat :=
  (List.range len).foldl (fun acc i => acc + (BigInt31.getLimb a off stride i).toNat * 2 ^ (31 * i)) 0
def limbsOK (a : Array UInt32) (off stride len : Nat) : Bool :=
  (List.range len).all fun i => (BigInt31.getLimb a off stride i).toNat < 2 ^ 31
def limbSigned (a : Array UInt32) (off stride len : Nat) : Int :=
  let v := limbVal a off stride len
  (v : Int) - (if 2 ^ (31 * len - 1) ≤ v ∧ 0 < len then (2 ^ (31 * len) : Int) else 0)
def touched (off stride len idx : Nat) : Bool := (List.range (len + 1)).any fun i => idx == off + i * stride
def frameEq (r a : Array UInt32) (keep : Nat → Bool) : Bool :=
  r.size == a.size && (List.range a.size).all fun i => !keep i || r[i]? == a[i]?
def ofNat (v len : Nat) : Array UInt32 := (List.range len).toArray.map fun i => (v / 2 ^ (31 * i) % 2 ^ 31).toUInt32

def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1 % m; let mut b := b % m; let mut e := e
  while e > 0 do
    if e % 2 == 1 then r := r * b % m
    b := b * b % m; e := e / 2
  return r
def isPrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  let mut d := 2
  while d * d ≤ n do
    if n % d == 0 then return false
    d := d + 1
  return true
def goodPrime (p p0i : UInt32) : Bool :=
  isPrime p.toNat && 4 * 2^30 < 3 * p.toNat && p.toNat < 2^31 && (p.toNat * p0i.toNat + 1) % 2^32 == 0
def rinv (p : Nat) : Nat := powMod (2^32 % p) (p - 2) p
def fromMont (p x : Nat) : Nat := x * rinv p % p
def goodNTTPrime (pr : SmallPrimeNTT.SmallPrime) : Bool :=
  let p := pr.p.toNat; let g := fromMont p pr.g.toNat; let ig := fromMont p pr.ig.toNat
  goodPrime pr.p pr.p0i && pr.R2.toNat == 2^64 % p && pr.g.toNat < p && pr.ig.toNat < p &&
  powMod g 1024 p == p - 1 && g * ig % p == 1   -- order 2048 ⇔ g^1024 = -1 (2048 = 2^11)
def brv : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, i => 2 * brv m i + i / 2 ^ m % 2
def nttPoint (pr : SmallPrimeNTT.SmallPrime) (logn i : Nat) : Nat :=
  let p := pr.p.toNat
  powMod (powMod (fromMont p pr.g.toNat) (2 ^ (10 - logn)) p) (2 * brv logn i + 1) p
def negaMul (n p : Nat) (a b : Array UInt32) : Array Nat := Id.run do
  let mut c := Array.replicate n (0 : Int)
  for i in [:n] do
    for j in [:n] do
      let t : Int := (a.getD i 0).toNat * (b.getD j 0).toNat
      if i + j < n then c := c.modify (i + j) (· + t) else c := c.modify (i + j - n) (· - t)
  return c.map fun x => (x % (p : Int)).toNat
def canon (p : Nat) (a : Array UInt32) (n : Nat) : Bool := (List.range n).all fun i => (a.getD i 0).toNat < p

/-! ## Driver -/
structure Res where
  name : String
  pass : Nat := 0
  total : Nat := 0
  first : Option String := none
def Res.add (r : Res) (ok : Bool) (info : Unit → String) : Res :=
  { r with total := r.total + 1, pass := r.pass + (if ok then 1 else 0),
           first := if ok || r.first.isSome then r.first else some (info ()) }
def Res.show (r : Res) : String :=
  s!"{r.name}: {r.pass}/{r.total}" ++ (match r.first with | none => "" | some s => s!"  FIRST FAIL: {s}")

def bp (i : Nat) : SmallPrimeNTT.SmallPrime := SmallPrimeNTT.PRIMES[i]!

def checkWords (N : Nat) : List Res := Id.run do
  let mut r : Rng := ⟨1⟩
  let mut add : Res := { name := "bi_mp_add_spec" }
  let mut sub : Res := { name := "bi_mp_sub_spec" }
  let mut half : Res := { name := "bi_mp_half_spec" }
  let mut mm : Res := { name := "bi_mp_mmul_spec" }
  let mut mm2 : Res := { name := "sp_mp_montymul_spec" }
  let mut set : Res := { name := "mp_set_spec" }
  let mut norm : Res := { name := "mp_norm_spec" }
  for t in [:N] do
    let pr := bp (t % 308); let P := pr.p.toNat
    let (a, r1) := r.below P; let (b, r2) := r1.below P; r := r2
    let A := a.toUInt32; let B := b.toUInt32
    let x := BigInt31.mp_add A B pr.p
    add := add.add (x.toNat < P && x.toNat == (a + b) % P) fun _ => s!"p={P} a={a} b={b} got {x}"
    let x := BigInt31.mp_sub A B pr.p
    sub := sub.add (x.toNat < P && x.toNat == (a + P - b) % P) fun _ => s!"p={P} a={a} b={b} got {x}"
    let x := BigInt31.mp_half A pr.p
    half := half.add (x.toNat < P && 2 * x.toNat % P == a) fun _ => s!"p={P} a={a} got {x}"
    let x := BigInt31.mp_mmul A B pr.p pr.p0i
    mm := mm.add (x.toNat < P && x.toNat * 2^32 % P == a * b % P) fun _ => s!"p={P} a={a} b={b} got {x}"
    let x := SmallPrimeNTT.mp_montymul A B pr.p pr.p0i
    mm2 := mm2.add (x.toNat < P && x.toNat * 2^32 % P == a * b % P) fun _ => s!"p={P} a={a} b={b} got {x}"
    let (v, r3) := r.below (2 * P - 1); r := r3
    let vi : Int := (v : Int) - (P - 1 : Nat)
    let x := SmallPrimeNTT.mp_set (Int32.ofInt vi) pr.p
    set := set.add (x.toNat < P && (x.toNat : Int) % P == vi % P) fun _ => s!"p={P} v={vi} got {x}"
    let y := (SmallPrimeNTT.mp_norm A pr.p).toInt
    norm := norm.add (y % P == (a : Int) % P && 2 * y.natAbs < P) fun _ => s!"p={P} x={a} got {y}"
  return [add, sub, half, mm, mm2, set, norm]

def checkZint (N : Nat) : List Res := Id.run do
  let mut r : Rng := ⟨2⟩
  let mut add : Res := { name := "zint_add_spec" }
  let mut sub : Res := { name := "zint_sub_spec" }
  let mut mul : Res := { name := "zint_mul_small_spec" }
  let mut ams : Res := { name := "zint_add_mul_small_spec" }
  let mut modu : Res := { name := "zint_mod_small_unsigned_spec" }
  let mut neg : Res := { name := "zint_negate_spec" }
  let mut nz : Res := { name := "zint_norm_zero_spec" }
  for t in [:N] do
    let (len, r1) := r.below 7; let (extra, r2) := r1.below 3; r := r2
    let (a, r1) := r.arr31 (len + extra); let (b, r2) := r1.arr31 (len + extra); r := r2
    -- edge cases: all-ones limbs on every 5th test
    let a := if t % 5 == 0 then a.map fun _ => (2^31 - 1 : Nat).toUInt32 else a
    let b := if t % 10 == 0 then b.map fun _ => (2^31 - 1 : Nat).toUInt32 else b
    let L := 2 ^ (31 * len)
    let va := limbVal a 0 1 len; let vb := limbVal b 0 1 len
    let (ra, ca) := BigInt31.zint_add a b len
    add := add.add (limbVal ra 0 1 len + ca.toNat * L == va + vb && ca.toNat ≤ 1 &&
      limbsOK ra 0 1 len && frameEq ra a (· ≥ len)) fun _ => s!"len={len} a={a} b={b}"
    let (rs, cs) := BigInt31.zint_sub a b len
    sub := sub.add ((limbVal rs 0 1 len : Int) - cs.toNat * L == (va : Int) - vb && cs.toNat ≤ 1 &&
      limbsOK rs 0 1 len && frameEq rs a (· ≥ len)) fun _ => s!"len={len} a={a} b={b}"
    let (x, r1) := r.word31; r := r1
    let x := if t % 7 == 0 then 2^31 - 1 else x
    let (rm, cm) := BigInt31.zint_mul_small a len x.toUInt32
    mul := mul.add (limbVal rm 0 1 len + cm.toNat * L == va * x && cm.toNat < 2^31 &&
      limbsOK rm 0 1 len && frameEq rm a (· ≥ len)) fun _ => s!"len={len} x={x} a={a}"
    -- strided add_mul_small
    let (stride, r1) := r.below 3; let (off, r2) := r1.below 3; r := r2
    let stride := stride + 1
    let (xx, r1) := r.arr31 (off + len * stride + 1 + extra); r := r1
    let xx := if t % 5 == 0 then xx.map fun _ => (2^31 - 1 : Nat).toUInt32 else xx
    let vx := limbVal xx off stride len
    let rr := BigInt31.zint_add_mul_small xx len off stride b x.toUInt32
    ams := ams.add (limbVal rr off stride (len + 1) == vx + vb * x && limbsOK rr off stride (len + 1) &&
      frameEq rr xx (fun i => !touched off stride len i)) fun _ => s!"len={len} off={off} stride={stride} s={x}"
    -- mod small
    let pr := bp (t % 308)
    let m := BigInt31.zint_mod_small_unsigned xx len off stride pr.p pr.p0i pr.R2
    modu := modu.add (m.toNat == vx % pr.p.toNat) fun _ => s!"len={len} off={off} stride={stride} p={pr.p} got {m}"
    -- negate
    let ctl : UInt32 := if t % 2 == 0 then 0 else 0xFFFFFFFF
    let rn := BigInt31.zint_negate a len ctl
    neg := neg.add (limbVal rn 0 1 len == (if ctl == 0 then va else (L - va) % L) &&
      limbsOK rn 0 1 len && frameEq rn a (· ≥ len)) fun _ => s!"len={len} ctl={ctl} a={a}"
    -- norm_zero: m random with len limbs (nonzero), x < m (sometimes near m/2)
    if len > 0 then
      let (mv, r1) := r.arr31 len; r := r1
      let mN := max 1 (limbVal mv 0 1 len)
      let (k, r1) := r.next; r := r1
      let xv := match t % 4 with
        | 0 => mN / 2 | 1 => (mN / 2 + 1) % mN | 2 => mN - 1 | _ => (k * 2^31 + t) % mN
      let mArr := ofNat mN len
      let base := ofNat 0 (off + len * stride + 1)
      let xs := (List.range len).foldl (fun acc i => BigInt31.setLimb acc off stride i (xv / 2^(31*i) % 2^31).toUInt32) base
      let rz := BigInt31.zint_norm_zero xs len off stride mArr
      let expect : Int := if mN < 2 * xv then (xv : Int) - mN else xv
      nz := nz.add (limbSigned rz off stride len == expect && limbsOK rz off stride len &&
        frameEq rz xs (fun i => !touched off stride len i)) fun _ => s!"len={len} m={mN} x={xv} got {limbSigned rz off stride len}"
  return [add, sub, mul, ams, modu, neg, nz]

def checkPrimes : Res := Id.run do
  let mut res : Res := { name := "PRIMES_good" }
  for i in [:SmallPrimeNTT.PRIMES.size] do
    let pr := bp i
    res := res.add (goodNTTPrime pr) fun _ => s!"index {i} p={pr.p}"
  return { res with name := s!"PRIMES_good (size {SmallPrimeNTT.PRIMES.size})" }

def checkNTT (reps : Nat) : List Res := Id.run do
  let mut r : Rng := ⟨3⟩
  let mut ev : Res := { name := "mp_NTT_eval" }
  let mut inv : Res := { name := "mp_iNTT_mp_NTT" }
  let mut mul : Res := { name := "mp_NTT_mul" }
  let mut gm : Res := { name := "mp_mkgmigm_fst" }
  for logn in [0:11] do
    let n := 2 ^ logn
    for t in [:(if logn ≤ 6 then reps else 2)] do
      let pr := bp ((logn * 31 + t * 7) % 308); let P := pr.p.toNat
      let (a, r1) := r.arrBelow n P; let (b, r2) := r1.arrBelow n P; r := r2
      let a := if t == 0 then a.map fun _ => (P - 1).toUInt32 else a
      let g1 := SmallPrimeNTT.mp_mkgm logn pr.g pr.p pr.p0i
      let (g2, ig) := SmallPrimeNTT.mp_mkgmigm logn pr.g pr.ig pr.p pr.p0i
      gm := gm.add (g1 == g2) fun _ => s!"logn={logn} p={P}"
      let ah := SmallPrimeNTT.mp_NTT logn a g1 pr.p pr.p0i
      if logn ≤ 7 then
        let okEv := ah.size == n && canon P ah n && (List.range n).all fun i =>
          let z := nttPoint pr logn i
          (ah.getD i 0).toNat == (List.range n).foldl (fun acc j => (acc + (a.getD j 0).toNat * powMod z j P) % P) 0
        ev := ev.add okEv fun _ => s!"logn={logn} p={P} a={a.toList.take 4}…"
      let back := SmallPrimeNTT.mp_iNTT logn ah ig pr.p pr.p0i
      inv := inv.add (back == a) fun _ => s!"logn={logn} p={P} a={a.toList.take 4}…"
      if logn ≤ 8 then
        let bh := SmallPrimeNTT.mp_NTT logn b g1 pr.p pr.p0i
        let ch := Array.ofFn fun i : Fin n => SmallPrimeNTT.mp_montymul
          (SmallPrimeNTT.mp_montymul (ah.getD i 0) (bh.getD i 0) pr.p pr.p0i) pr.R2 pr.p pr.p0i
        let c := SmallPrimeNTT.mp_iNTT logn ch ig pr.p pr.p0i
        let want := negaMul n P a b
        mul := mul.add (canon P c n && (List.range n).all fun k => (c.getD k 0).toNat == want[k]!)
          fun _ => s!"logn={logn} p={P}"
  return [ev, inv, mul, gm]

end LevelBCheck

open LevelBCheck in
#eval do
  for x in checkWords 3000 do IO.println x.show
  for x in checkZint 3000 do IO.println x.show
  IO.println checkPrimes.show
  for x in checkNTT 12 do IO.println x.show
