module

public import EvenPowerDigits.MomentChecks
meta import EvenPowerDigits.MomentChecks

public section

open Lean Elab Term

namespace EvenPowerDigits.Moment

private meta def weights (m step pad : Nat) : Array Nat := Id.run do
  let mut w := #[]
  for i in [:10*m] do
    let h := max (width (i*step)) (width ((i+1)*step))
    w := w.push ((h*denom) / (5*Grid.scale) + pad + 1)
  return w

private meta def candidate (w : Array Nat) (d m iterations : Nat) : Array Nat := Id.run do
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
private meta partial def pack (v : Array Nat) (i len : Nat) : Expr :=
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
