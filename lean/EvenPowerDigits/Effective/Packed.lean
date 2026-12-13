import EvenPowerDigits.Numerical
import ExplicitCore

/-!
Second use of the packed decimal counts. The earlier argument only needs
a positive test vector. Here we also verify the generating recurrence at
every level and the attained imbalance at depth nineteen.
-/

namespace EvenPowerDigits.Effective

open Certificate

noncomputable def v0 : Nat → Nat := wordWeights 0
noncomputable def v1 : Nat → Nat := wordWeights 1
noncomputable def v2 : Nat → Nat := wordWeights 2
noncomputable def v3 : Nat → Nat := wordWeights 3
noncomputable def v4 : Nat → Nat := wordWeights 4
noncomputable def v5 : Nat → Nat := wordWeights 5
noncomputable def v6 : Nat → Nat := wordWeights 6
noncomputable def v7 : Nat → Nat := wordWeights 7
noncomputable def v8 : Nat → Nat := wordWeights 8
noncomputable def v9 : Nat → Nat := wordWeights 9
noncomputable def v10 : Nat → Nat := wordWeights 10
noncomputable def v11 : Nat → Nat := wordWeights 11
noncomputable def v12 : Nat → Nat := wordWeights 12
noncomputable def v13 : Nat → Nat := wordWeights 13
noncomputable def v14 : Nat → Nat := wordWeights 14
noncomputable def v15 : Nat → Nat := wordWeights 15
noncomputable def v16 : Nat → Nat := wordWeights 16
noncomputable def v17 : Nat → Nat := wordWeights 17
noncomputable def v18 : Nat → Nat := wordWeights 18

noncomputable def packed : Nat → Nat → Nat
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | 7 => v7
  | 8 => v8
  | 9 => v9
  | 10 => v10
  | 11 => v11
  | 12 => v12
  | 13 => v13
  | 14 => v14
  | 15 => v15
  | 16 => v16
  | 17 => v17
  | 18 => v18
  | 19 => weights
  | _ => fun _ => 0

def update (v : Nat → Nat) (n b u : Nat) : Nat :=
  let i := u / 2 + 2*n
  v (i*b % n) + v ((i-1)*b % n) +
    if u%2 = 0 then v ((i-2)*b % n) else 0

def verify (v w : Nat → Nat) (t u : Nat) : Bool :=
  Nat.beq (w u) (update v (2^t) (Explicit.inverse (2^t)) u)

noncomputable def step (t : Nat) : Nat → Bool := verify (packed t) (packed (t+1)) t

def diff (v : Nat → Nat) (u : Nat) : Nat :=
  let x := 2 * update v 524288 314573 u
  let y := 5 * v (u % 524288)
  x - y + (y - x)

noncomputable def last (u : Nat) : Bool :=
  let y := weights (u % 524288)
  Nat.ble 27494684 y && Nat.ble y 47150286 &&
    Nat.ble (29883391 * diff weights u) (677 * y)

theorem low_hit : weights 23965 = 27494684 := by decide +kernel
theorem high_hit : weights 12816 = 47150286 := by decide +kernel
theorem imbalance_hit :
    29883391 * diff weights 172947 = 677 * weights (172947 % 524288) := by decide +kernel

theorem pair {f : Nat → Bool} {k i : Nat}
    (l : allRows f k (i*2) = true) (r : allRows f k (i*2+1) = true) :
    allRows f (k+1) i = true := by rw [allRows, l, r]; rfl

/-- Each kernel reduction in a full block covers 2048 entries. -/
macro "checkPackedBlock" : tactic => `(tactic|
  (apply pair <;> apply pair <;> apply pair <;> apply pair <;> apply pair <;> decide +kernel))

end EvenPowerDigits.Effective
