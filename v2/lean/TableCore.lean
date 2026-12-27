import SearchCore

/-!
Production of the full 81-entry histograms in Section 8. This independent
traversal starts with canonical exponents e in [0,P_j), including e < j.
Adding P_80 lets us use ordinary residues at all depths.

Each node increments its own depth. Once we reach depth 19, the count
runs on the 19-digit affine block, then examines any remaining digits
one at a time. Only one exponent remains at depth 38. Separate tasks
visit the disjoint subtrees at depth 7. The pure recursive definitions
also specify the sequential computation.
-/

namespace EvenPowerDigits.Search.Table

def blank := Array.replicate 81 (0:Nat)

@[inline] def bump (j : Nat) (v : Array Nat) := v.modify j Nat.succ

def merge (x y : Array Nat) := Array.zipWith (· + ·) x y

@[inline] def each (f : Nat → Array Nat → Array Nat) (v : Array Nat) :=
  f 4 (f 3 (f 2 (f 1 (f 0 v))))

def trail : Nat → Nat → Array Nat → Array Nat
  | 0, _, v => bump 80 v
  | k+1, x, v =>
    let v := bump (80-(k+1)) v
    if x%10 < 5 then trail k (x/10) v else v

/-- At depth j=38-k the remaining parameters are u+p*t ≤ M. -/
def middle (a g M : Nat) : Nat → Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, u, _, v => trail 42 (a * power g 26 u % modulus / 10^38) v
  | k+1, x, slope, u, p, v =>
    let v := bump (38-(k+1)) v
    if p > M then
      if x%10 < 5 then middle a g M k (x/10) (slope/2) u (5*p) v else v
    else each (fun d v =>
      let y := x + d*slope
      if y%10 < 5 ∧ u+d*p ≤ M then
        middle a g M k (y/10) (slope/2) (u+d*p) (5*p) v
      else v) v

/-- At depth j=19-k the representative is e, the period is p and
the residue and multiplier modulo 10^80 are a and g. -/
def before (N : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | 0, e, p, a, g, _, v =>
    middle a g ((N-e)/p) 19 (a % 10^38 / 10^19) (a * (g-1) % 10^38 / 10^19) 0 1 v
  | k+1, e, p, a, g, b, v =>
    let next := g^5 % modulus
    each (fun d v =>
      let z := a*g^d % modulus
      if z/b%10 < 5 ∧ e+p*d ≤ N then
        before N k (e+p*d) (5*p) z next (b*10) v
      else v) (bump (19-(k+1)) v)

abbrev Job := Task (Array Nat)

def plant (N : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → List Job
  | 0, e, p, a, g, b => [Task.spawn fun _ => before N 12 e p a g b blank]
  | k+1, e, p, a, g, b =>
    let next := g^5 % modulus
    Task.pure (bump (7-(k+1)) blank) :: (List.range 5).flatMap fun d =>
      let z := a*g^d % modulus
      if z/b%10 < 5 ∧ e+p*d ≤ N then
        plant N k (e+p*d) (5*p) z next (b*10)
      else []

def jobs (N : Nat) (e : Nat) :=
  plant N 6 e 4 (power 2 187 (e+4*5^79)) 16 10

def collect (jobs : List Job) : Array Nat :=
  jobs.foldl (fun v j => merge v j.get) blank

def histogram (N : Nat) := bump 0 (collect (jobs N 1 ++ jobs N 2))

end EvenPowerDigits.Search.Table
