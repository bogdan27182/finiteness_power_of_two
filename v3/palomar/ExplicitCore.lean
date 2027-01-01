module



@[expose] public section
/-! Exact integer calculations for Section 6 and the last part of the appendix.
The certificates are generated in memory. All comparisons use unbounded naturals. -/

namespace EvenPowerDigits.Explicit

@[inline] def entry (v : Array Nat) (i : Nat) : Nat :=
  if h : i < v.size then v[i] else 0

/-- Inverse of 5 modulo a power of 2. -/
def inverse (n : Nat) : Nat :=
  let c := match n % 5 with
    | 1 => 4
    | 2 => 2
    | 3 => 3
    | _ => 1
  (1 + c*n) / 5

/-- The extra 2n prevents truncated subtraction, including at the first step. -/
@[inline] def row (v : Array Nat) (n b u : Nat) : Nat :=
  let i := u / 2 + 2*n
  entry v (i*b % n) + entry v ((i-1)*b % n) +
    if u%2 = 0 then entry v ((i-2)*b % n) else 0

def counts : Nat → Array Nat
  | 0 => #[1]
  | t+1 =>
    let v := counts t
    let n := 2^t
    let b := inverse n
    Array.ofFn (n := 2*n) fun i => row v n b i.val

/-- Alternate two buffers throughout both passes. Up to level t only the
first 2^j entries of the input are used. Subsequent updates keep both arrays
at level t. This also keeps the working set bounded for large vectors. -/
def vector (t h : Nat) : Array Nat := Id.run do
  let size := 2^t
  let mut v := (Array.replicate size 0).set! 0 (2^48)
  let mut w := Array.replicate size 1
  for j in [:t] do
    let n := 2^j
    let b := inverse n
    for i in [:2*n] do
      w := w.set! i (2 * row v n b i / 5)
    let tmp := v
    v := w
    w := tmp
  let b := inverse size
  for _ in [:h] do
    for i in [:size] do
      w := w.set! i (2 * max (row v size b i) (row v size b (i+size)) / 5)
    let tmp := v
    v := w
    w := tmp
  return v

@[specialize] def sweep (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && sweep p n

def checkVector (v : Array Nat) : Bool :=
  let n := 2^30
  let b := inverse n
  let low := 212729121707205
  let high := 364807976076022
  let p := 577622413095564
  let q := 231048964824564
  sweep (fun u =>
    let a := entry v (u%n)
    Nat.ble low a && Nat.ble a high && Nat.ble (q * row v n b u) (p * a)) (2*n) &&
  !sweep (fun i => entry v i != low) n &&
  !sweep (fun i => entry v i != high) n &&
  !sweep (fun u => q * row v n b u != p * entry v (u%n)) (2*n)

def explicitCheck (t h : Nat) : Bool := checkVector (vector t h)

def discrepancy (v : Array Nat) (n b u : Nat) : Nat :=
  let x := 2 * row v n b u
  let y := 5 * entry v (u % n)
  x - y + (y - x)

def imbalanceCheck (t p q : Nat) : Bool :=
  let n := 2^t
  let b := inverse n
  let v := counts t
  sweep (fun u => 0 < entry v (u%n) &&
    Nat.ble (q * discrepancy v n b u) (p * entry v (u%n))) (2*n) &&
  !sweep (fun u => q * discrepancy v n b u != p * entry v (u%n)) (2*n)

end EvenPowerDigits.Explicit
