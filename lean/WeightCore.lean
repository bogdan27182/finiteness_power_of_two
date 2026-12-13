import TableCore

/-! A separate traversal for all columns of the Section 7 table.
For each weight and depth we count all states, and separately the
roots and states reached by adding a nonzero digit. -/

namespace EvenPowerDigits.Search.Table

@[inline] def slot (j h : Nat) (fresh : Bool) :=
  j*26 + (if fresh then 13 else 0) + h

@[inline] def record (j h : Nat) (fresh : Bool) (v : Array Nat) :=
  let v := bump (slot j h false) v
  if fresh then bump (slot j h true) v else v

def visit : Nat → Nat → Nat → Nat → Nat → Bool → Array Nat → Array Nat
  | 0, _, _, _, h, fresh, v => record 80 h fresh v
  | k+1, a, g, b, h, fresh, v =>
    let next := g^5 % modulus
    each (fun d v =>
      if d ≠ 0 ∧ h = 12 then v else
        let z := a * g^d % modulus
        if z/b%10 < 5 then
          visit k z next (b*10) (h + if d = 0 then 0 else 1) (d != 0) v
        else v) (record (80-(k+1)) h fresh v)

def beginAt (r : Nat) := visit 79 (power 2 187 (r+4*5^79)) 16 10 0 true

def weights (initial : Nat) := beginAt 2 (beginAt 1 (Array.replicate (81*26) initial))

/-- Sum the entries at depths 1,...,n and remember the last positive depth. -/
def reduceCounts (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let prev := reduceCounts f j
    let x := f (j+1)
    (prev.1+x, if x = 0 then prev.2 else j+1)

def stats (v : Array Nat) (h : Nat) :=
  let all := reduceCounts (fun j => v[slot j h false]?.getD 0) 80
  let new := reduceCounts (fun j => v[slot j h true]?.getD 0) 80
  (new.1,all.1,all.2)

def statistics (initial : Nat) :=
  let v := weights initial
  ((List.range 13).map (stats v),decide (v[slot 64 12 true]?.getD 0 > 0))

end EvenPowerDigits.Search.Table
