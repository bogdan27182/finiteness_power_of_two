module

public import Lean

@[expose] public section


/-! Produce a candidate periodic weight for the decimal word bounds.

Only the checker below is used in the mathematical argument. The elaborator
emits a closed function of type Nat → Nat. A mistake in the histogram or
its packing would still have to pass the same kernel inequalities.
-/

open Lean Elab Term

namespace EvenPowerDigits.Certificate

/-- Compute a vector of word counts by appending one new units digit at each pass. -/
private meta def counts (t : Nat) : Array Nat := Id.run do
  let mut w := #[1]
  for _ in [:t] do
    let mut m := Array.replicate (2*w.size) 0
    for i in [:w.size] do
      for a in [:5] do
        let j := (10*i+a) % m.size
        m := m.set! j (m[j]! + w[i]!)
    w := m
  return w

/-- Each leaf stores 256 consecutive 32-bit entries, low index first. -/
def leafWeight (p len r : Nat) :=
  Nat.mod (Nat.shiftRight p (Nat.mul (Nat.mod r len) 32)) 4294967296

def chooseWeight (cut : Nat) (lo hi : Nat → Nat) (r : Nat) :=
  cond (Nat.ble cut r) (hi r) (lo r)

private meta partial def pack (w : Array Nat) (i len : Nat) : Expr :=
  if len ≤ 256 then
    let p := (List.range len).foldr (fun j z => w[i+j]! + (z <<< 32)) 0
    mkApp2 (mkConst ``leafWeight) (mkRawNatLit p) (mkRawNatLit len)
  else
    let h := len / 2
    mkApp3 (mkConst ``chooseWeight) (mkRawNatLit (i+h))
      (pack w i h) (pack w (i+h) h)

elab "wordWeights " t:num : term => do
  let w := counts t.getNat
  return pack w 0 w.size

/-- For u = 2i + p, the allowed units digits are p and p+2,
together with 4 if p = 0. The number b inverts 5 modulo n. -/
def row (v : Nat → Nat) (n b u : Nat) : Nat :=
  let i := u / 2 + n
  v (i*b % n) + v ((i-1)*b % n) + (if u%2 = 0 then v ((i-2)*b % n) else 0)

/-- Check positivity, a common cap and both transfer inequalities.
All operations here are on unbounded naturals. -/
def test (v : Nat → Nat) (n b p q d u : Nat) : Bool :=
  let a := v (u%n)
  let r := d * row v n b u
  Nat.ble 1 a && Nat.ble a (2^32) && Nat.ble (p*a) r && Nat.ble r (q*a)

/-- Check every index from i·2^k to (i+1)·2^k, excluding the upper endpoint. -/
def allRows (f : Nat → Bool) : Nat → Nat → Bool
  | 0, i => f i
  | k+1, i => allRows f k (i*2) && allRows f k (i*2+1)

end EvenPowerDigits.Certificate
