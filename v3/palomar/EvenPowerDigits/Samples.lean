module

public import EvenPowerDigits.WeightTable

@[expose] public section


/-! Natural numbers used for the grid certificate. The scale makes the initial
quadratic approximation exact before fourteen applications of cos(2x). -/

namespace EvenPowerDigits.Grid

def scale : Nat := 2 * (2000000000 * 16384)^2

def step (v : Nat) := 2 * ((v - scale) + (scale - v))^2 / scale

def iterate (a : Nat) : Nat → Nat
  | 0 => 2 * scale - a^2
  | n+1 => step (iterate a n)

/-- Approximation to scale times (1 + cos(2πj/4000)). -/
def sample (j : Nat) : Nat :=
  let r := j % 4000
  iterate (3141592 * min r (4000-r)) 14

def positive (r : Nat) :=
  1115 * sample r + 204 * sample (5*r) + 180 * sample (9*r) +
    131 * sample (10*r) + 24 * sample (40*r)

def negative (r : Nat) :=
  364 * sample (3*r) + 150 * sample (7*r) + 127 * sample (20*r)

def onArc (j : Nat) := Nat.ble j 1780 && Nat.ble (j % 400) 180

def gridTest (j : Nat) : Bool :=
  let r := j + 3110
  Nat.ble (2 * negative r + (if onArc j then 4041 else 28) * scale) (2 * positive r)

set_option maxHeartbeats 0 in
theorem grid_checked : Certificate.allRows gridTest 12 0 = true := by
  decide +kernel

end EvenPowerDigits.Grid
