import EvenPowerDigits.MomentTable

/-! The supremum norm certificate for Lemma 3.2. We use 40 subintervals
per cell, all sharing a common upper bound. Only the two kernel checks on
the resulting functions are needed for validity. -/

open Lean Elab Term

namespace EvenPowerDigits.Moment.Sup

def peak (f : Nat → Nat) :=
  max (max (f 0) (f 1)) (max (f 2) (max (f 3) (f 4)))

def check (W V : Nat → Nat) (s : Nat) : Bool :=
  if s < 781250 then
    let i := s / 78125
    let a := s % 78125
    let x := i + 10 * (a%5)
    let y := i + 10 * (a%5+5)
    let T := term V 78125 15625 x y (W x) (W y) a
    Nat.ble 1 (V s) && Nat.ble (V s) 4294967296 &&
      Nat.ble (1000 * peak T) (1001 * (denom * V s))
  else true

private def weights : Array Nat := Id.run do
  let mut w := #[]
  for i in [:100] do
    let mut h := 0
    for j in [:41] do
      h := max h (width (40*i+j))
    w := w.push ((h*denom) / (5*Grid.scale) + 8)
  return w

private def candidate (w : Array Nat) (iterations : Nat) : Array Nat := Id.run do
  let mut v := Array.replicate 781250 1000000000
  for _ in [:iterations] do
    let mut u := Array.mkEmpty 781250
    for i in [:10] do
      for a in [:78125] do
        let x := i + 10 * (a%5)
        let y := i + 10 * (a%5+5)
        let T := term (fun r => v[r]!) 78125 15625 x y w[x]! w[y]! a
        u := u.push (peak T / denom)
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

elab "supWeights" : term => do
  return pack weights 0 128

elab "supVector " n:num : term => do
  let v := candidate weights n.getNat
  for i in [:v.size] do
    unless check (fun i => weights[i]!) (fun i => v[i]!) i do
      throwError "bad candidate at {i}"
  return pack v 0 1048576

end EvenPowerDigits.Moment.Sup
