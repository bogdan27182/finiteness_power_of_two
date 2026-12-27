module

public import EvenPowerDigits.Samples

@[expose] public section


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

end EvenPowerDigits.Moment
