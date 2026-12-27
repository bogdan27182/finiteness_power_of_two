import EvenPowerDigits.Sup.Vector

/-! Each block covers 65536 rows. Each kernel reduction only needs the
working memory for 2048 consecutive rows. The block modules can be built
independently. -/

namespace EvenPowerDigits.Moment.Sup

open Certificate

theorem pair {k i : Nat}
    (l : allRows test k (i*2) = true) (r : allRows test k (i*2+1) = true) :
    allRows test (k+1) i = true := by rw [allRows,l,r]; rfl

macro "checkSupBlock" : tactic => `(tactic|
  (apply pair <;> apply pair <;> apply pair <;> apply pair <;> apply pair <;> decide +kernel))

set_option maxHeartbeats 0 in
theorem weights_checked : allRows (checkW (fun x => W (x/40)) 400 1 7) 12 0 = true := by decide +kernel

/-- All indices above the table are vacuous in check. -/
theorem beyond {k i : Nat} (h : 781250 ≤ i*2^k) : allRows test k i = true := by
  induction k generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at h
    rw [allRows, test, check, if_neg (Nat.not_lt.mpr h)]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hl : 781250 ≤ i*2*2^k := by
      rw [Nat.mul_two, Nat.mul_comm (i+i), Nat.mul_add, Nat.mul_comm (2^k)]
      rwa [Nat.mul_two, Nat.mul_add] at h
    have hr : 781250 ≤ (i*2+1)*2^k := Nat.le_trans hl (Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact pair (ih hl) (ih hr)

end EvenPowerDigits.Moment.Sup
