module



@[expose] public section
/-!
Efficient finite tests for Section 8. This file only uses Lean's natural
numbers. The soundness proof is in EvenPowerDigits/Search/Bounded.lean.

An index i represents m = 80 + i + 4·5^8 t. The search first tests nine
digits, then visits the compatible lifts up to depth 19. At that depth
the next 19 digits are affine in t. This makes most of the arithmetic fit
in small naturals. The last 42 digits use modular exponentiation again.
A true result always means exclusion.
-/
namespace EvenPowerDigits.Search

def modulus : Nat := 10^80

/-- Modular exponentiation with an explicit bound on the number of bits. -/
def power (x : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, t =>
    let z := power x k (t/2)
    if t%2 == 0 then z*z % modulus else z*z*x % modulus

def bad : Nat → Nat → Bool
  | 0, _ => false
  | k+1, x => x%10 >= 5 || bad k (x/10)

@[inline] def five (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

def lastTest (a g u : Nat) : Bool :=
  bad 42 (a * power g 26 u % modulus / 10^38)

/-- In this subtree the remaining parameter is u+p*t < 65536000.
The remaining digits of the affine block are those of x+v*t. -/
def walk (a g : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, u, p => p >= 65536000 && lastTest a g u
  | k+1, x, v, u, p =>
    if p >= 65536000 then bad (k+1) x || lastTest a g u
    else five fun d =>
      let y := x + d*v
      y%10 >= 5 || u + d*p >= 65536000 ||
        walk a g k (y/10) (v/2) (u+d*p) (5*p)

def affine (a g : Nat) : Bool :=
  walk a g 19 (a % 10^38 / 10^19) (a * (g-1) % 10^38 / 10^19) 0 1

/-- At depth j, a and g represent 2^e and 2^(4·5^(j-1)) modulo 10^80. -/
def lift : Nat → Nat → Nat → Nat → Bool
  | 0, a, g, _ => affine a g
  | k+1, a, g, b =>
    let next := g^5 % modulus
    five fun d =>
      let z := a * g^d % modulus
      (z/b)%10 >= 5 || lift k z next (b*10)

def root (i : Nat) : Bool :=
  if i >= 1562500 then true else
    let a := power 2 21 (80+i)
    bad 9 a || lift 10 a (power 2 21 1562500) (10^9)

def region : Nat → Nat → Bool
  | 0, i => root i
  | k+1, i => region k (i*2) && region k (i*2+1)

end EvenPowerDigits.Search
