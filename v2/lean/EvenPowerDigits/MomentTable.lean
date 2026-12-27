import EvenPowerDigits.Samples

/-! Integer candidate generation and the two finite tests for the fourth
moment. The generator is outside the proof. Only the returned functions
and the kernel reductions of the tests enter the certificate. -/

open Lean Elab Term

namespace EvenPowerDigits.Moment

def denom : Nat := 1000000

/-- Twice the two shifted cosine samples. The signed numerator is this
integer minus three times the grid scale. -/
def raw (j : Nat) := 2*Grid.sample j + 2*Grid.sample (2*j)

def width (j : Nat) :=
  let v := raw j
  let c := 3*Grid.scale
  (v-c) + (c-v)

def endpoint (j p W : Nat) : Bool :=
  Nat.ble (width j * denom + p * (5*Grid.scale)) (W * (5*Grid.scale))

def checkW (W : Nat → Nat) (m step p i : Nat) : Bool :=
  if i < 10*m then
    endpoint (i*step) p (W i) && endpoint ((i+1)*step) p (W i)
  else true

def idx (N stride a b u : Nat) :=
  ((N+1)/2 * (a/5 + stride*b + N - u)) % N

def term (V : Nat → Nat) (N stride x y wx wy a b : Nat) :=
  wx * V (x/10*N + idx N stride a b 0) +
  wy * V (y/10*N + idx N stride a b 1)

def five (f : Nat → Nat) :=
  f 0 ^ 4 + f 1 ^ 4 + f 2 ^ 4 + f 3 ^ 4 + f 4 ^ 4

def checkV (W V : Nat → Nat) (m N stride p s : Nat) : Bool :=
  if s < m*N then
    let i := s / N
    let a := s % N
    let x := i + m * (a%5)
    let y := i + m * (a%5+5)
    let T := term V N stride x y (W x) (W y) a
    Nat.ble 1 (V s) && Nat.ble (V s) 4294967296 &&
      Nat.ble (100 * five T) (p * (denom * V s)^4)
  else true

private def weights (m step pad : Nat) : Array Nat := Id.run do
  let mut w := #[]
  for i in [:10*m] do
    let h := max (width (i*step)) (width ((i+1)*step))
    w := w.push ((h*denom) / (5*Grid.scale) + pad + 1)
  return w

private def candidate (w : Array Nat) (d m iterations : Nat) : Array Nat := Id.run do
  let stride := 5^d
  let n := 5*stride
  let mut v := Array.replicate (m*n) 10000000
  for _ in [:iterations] do
    let mut u := Array.mkEmpty (m*n)
    for i in [:m] do
      for a in [:n] do
        let x := i + m * (a%5)
        let y := i + m * (a%5+5)
        let T := term (fun r => v[r]!) n stride x y w[x]! w[y]! a
        u := u.push ((five T).sqrt.sqrt / denom)
    v := u
  return v

/-- Use power-of-two leaves so that the local index is a remainder. -/
private partial def pack (v : Array Nat) (i len : Nat) : Expr :=
  if len ≤ 256 then
    let p := (List.range len).foldr (fun j z => v[i+j]?.getD 0 + (z <<< 32)) 0
    mkApp2 (mkConst ``Certificate.leafWeight) (mkRawNatLit p) (mkRawNatLit len)
  else
    let h := len / 2
    mkApp3 (mkConst ``Certificate.chooseWeight) (mkRawNatLit (i+h))
      (pack v i h) (pack v (i+h) h)

elab "phiWeights " m:num step:num pad:num : term => do
  let w := weights m.getNat step.getNat pad.getNat
  return pack w 0 (2^(w.size.log2+1))

elab "momentWeights " d:num m:num step:num pad:num iterations:num : term => do
  let v := candidate (weights m.getNat step.getNat pad.getNat) d.getNat m.getNat iterations.getNat
  return pack v 0 (2^(v.size.log2+1))

end EvenPowerDigits.Moment
