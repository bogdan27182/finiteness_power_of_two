module



@[expose] public section
/-!
Exact integer calculations from the numerical appendix.
No floating point operations, numerical data files or external solvers.
-/

namespace EvenPowerDigits.Appendix

def S : Nat := 10^10

/-- Write x = z / base. The denominator of the nth partial sum is
base^(2n) (2n)!. -/
def base : Nat := 4000 * 10^11

def factor (n : Nat) : Nat := base^2 * ((2*n+1)*(2*n+2))

def denominator : Nat → Nat
  | 0 => 1
  | n+1 => denominator n * factor n

def numerator (z : Nat) : Nat → Int
  | 0 => 1
  | n+1 => numerator z n * factor n + (-(z:Int)^2)^(n+1)

def half (j : Nat) :=
  let r := j % 4000
  min r (4000-r)

def arg (j : Nat) := 2 * 314159265359 * half j

def C (j : Nat) : Int := (S * numerator (arg j) 12) / (denominator 12 : Int)

def B (j : Nat) : Int :=
  let k := j+3110
  1000*(S:Int) + (1115*C k - 364*C (3*k) + 204*C (5*k) - 150*C (7*k)
    + 180*C (9*k) + 131*C (10*k) - 127*C (20*k) + 24*C (40*k))

def grid (j : Nat) : Bool :=
  if j < 4000 then
    let b := B j
    decide (19826942867 ≤ b) &&
      (if j ≤ 1780 ∧ j%400 ≤ 180 then decide (20077820817702 ≤ b) else true)
  else true

def A (m x : Nat) : Int :=
  let j := x * (4000/(10*m))
  (S:Int) + 2*C j + 2*C (2*j)

def ceilDiv (a b : Nat) := (a+b-1)/b

def W (m x : Nat) : Nat :=
  min S (ceilDiv (max (A m x).natAbs (A m (x+1)).natAbs + 8) 5 +
    ceilDiv (10*S) ((10*m)^2))

inductive Mode where
  | fourth
  | peak

def Mode.eval (p : Mode) (f : Nat → Nat) : Nat :=
  match p with
  | .fourth => (f 0)^4 + (f 1)^4 + (f 2)^4 + (f 3)^4 + (f 4)^4
  | .peak => max (max (max (max (f 0) (f 1)) (f 2)) (f 3)) (f 4)

def Mode.root (p : Mode) (x : Nat) : Nat :=
  match p with
  | .fourth => x.sqrt.sqrt
  | .peak => x

def Mode.scale : Mode → Nat
  | .fourth => 1
  | .peak => 10000

def Mode.exponent : Mode → Nat
  | .fourth => 4
  | .peak => 1

/-- d+1 is the paper's residue depth. The last two fields of a test
identify a proposed maximizer, never used to generate the vector. -/
structure Parameters where
  p : Mode
  d : Nat
  m : Nat
  seed : Nat
  updates : Nat
  rate : Nat
  i : Nat
  a : Nat

def small : Parameters := ⟨.fourth,2,40,10^7,16,1540,2,123⟩
def large : Parameters := ⟨.fourth,5,100,10^7,24,1410,0,2841⟩
def uniform : Parameters := ⟨.peak,6,10,10^12,20,1001,0,28409⟩

namespace Parameters

def N (q : Parameters) := 5^(q.d+1)
def size (q : Parameters) := q.m*q.N
def winner (q : Parameters) := q.i*q.N+q.a

def weights (q : Parameters) := Array.ofFn (fun x : Fin (10*q.m) => W q.m x.val)

def T (q : Parameters) (w v : Array Nat) (i a b : Nat) : Nat :=
  let x := i + q.m*(a%5)
  let y := i + q.m*(a%5+5)
  let u := a/5 + 5^q.d*b + q.N
  let inv := (q.N+1)/2
  w.getD x 0 * v.getD (x/10*q.N + (inv*u)%q.N) 0 +
  w.getD y 0 * v.getD (y/10*q.N + (inv*(u-1))%q.N) 0

def score (q : Parameters) (w v : Array Nat) (j : Nat) :=
  q.p.eval (q.T w v (j/q.N) (j%q.N))

def divisor (q : Parameters) (v : Array Nat) (j : Nat) :=
  (S * v.getD j 0)^q.p.exponent

/-- Candidate generator for the separate packed certificate. -/
def advance (q : Parameters) (w v : Array Nat) : Array Nat :=
  Array.ofFn fun j : Fin q.size => q.p.root (q.score w v j.val) / S

def vector (q : Parameters) (w : Array Nat) : Nat → Array Nat
  | 0 => Array.replicate q.size q.seed
  | n+1 =>
    let v := q.vector w n
    Array.ofFn fun j : Fin q.size => q.p.root (q.score w v j.val) / S

def last (q : Parameters) := q.vector q.weights q.updates

def test (q : Parameters) : Bool :=
  let w := q.weights
  let v := q.vector w q.updates
  let u := q.score w v q.winner
  let z := q.divisor v q.winner
  decide (1000*u < q.rate*z) &&
  (Array.ofFn fun j : Fin q.size =>
    let x := v.getD j.val 0
    decide (q.p.scale ≤ x ∧ x ≤ 4294967296*q.p.scale ∧
      q.score w v j.val * z ≤ u * q.divisor v j.val)).all id

end Parameters
end EvenPowerDigits.Appendix
