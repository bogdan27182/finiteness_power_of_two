module

public import EvenPowerDigits.DigitTest

@[expose] public section


/-! The polynomial in Section 4. The estimates on the continuum and the
mean over each progression are separate hypotheses in this module. -/

namespace EvenPowerDigits

open Finset

def frequency : Fin 8 → ℕ := ![1, 3, 5, 7, 9, 10, 20, 40]
def coefficient : Fin 8 → ℤ := ![1115, -364, 204, -150, 180, 131, -127, 24]

noncomputable def digitPolynomial (x : ℝ) :=
  1 + (∑ i : Fin 8, (coefficient i : ℝ) *
    Real.cos (2 * Real.pi * frequency i * (x - 89/400))) / 1000

theorem coefficient_mass :
    (1:ℝ) + (∑ i : Fin 8, ((coefficient i).natAbs : ℝ)) / 1000 = 3.295 := by
  have hc : (∑ i : Fin 8, (coefficient i).natAbs) = 2295 := by
    simp [Fin.sum_univ_succ, coefficient]
  rw [← Nat.cast_sum, hc]
  norm_num

theorem frequency_bounds (i : Fin 8) :
    1 ≤ frequency i ∧ frequency i ≤ 40 ∧ ¬25 ∣ frequency i := by
  revert i
  decide +kernel

/-- After removing the leading zero coefficients from a base-100 frequency,
the remaining integer is divisible by 5 at most once. -/
theorem frequency_tail (i : Fin 8) (z : ℤ) :
    ¬ (25:ℤ) ∣ (frequency i : ℤ) + 100*z ∧
    ¬ (25:ℤ) ∣ -(frequency i : ℤ) + 100*z := by
  have h : ¬ (25:ℤ) ∣ (frequency i : ℤ) := by exact_mod_cast (frequency_bounds i).2.2
  omega

theorem frequency_unique {a b x y : ℤ} (ha : |a| ≤ 40) (hb : |b| ≤ 40)
    (he : a + 100*x = b + 100*y) : a = b ∧ x = y := by
  rw [abs_le] at ha hb
  omega

theorem full_length (l : ℕ) : 2*fullHeight (l+1)+1 ≤ topIndex (l+1) := by
  unfold fullHeight topIndex
  omega

theorem short_length (l : ℕ) : 2*shortHeight (l+1)+1 ≤ topIndex (l+1) := by
  unfold shortHeight topIndex
  omega

end EvenPowerDigits
