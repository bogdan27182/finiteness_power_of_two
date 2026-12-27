import SearchCore

/-! The depth-80 traversal from the second calculation of Section 7.
The remaining budget h counts nonzero digits. Zero is always an allowed
choice, even after the budget has reached zero. -/

namespace EvenPowerDigits.Search

def sparse : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | k+1, a, g, b, h =>
    let next := g^5 % modulus
    five fun d =>
      if d ≠ 0 ∧ h = 0 then true else
        let z := a * g^d % modulus
        z/b%10 >= 5 ||
          sparse k z next (b*10) (h - (if d = 0 then 0 else 1))

def sparseRoot (h r : Nat) : Bool :=
  sparse 79 (power 2 187 (r+4*5^79)) 16 10 h

def through (h : Nat) := sparseRoot h 1 && sparseRoot h 2

end EvenPowerDigits.Search
