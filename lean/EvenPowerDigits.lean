import EvenPowerDigits.Short
import EvenPowerDigits.FullCertificate

/-! The two-block theorems for powers of two with few odd decimal digits. -/

namespace EvenPowerDigits

/-- The depth-six transfer, using 100 incoming intervals. -/
noncomputable def fullWitness : Moment.Witness 5 100 1.41 := by
  rw [show (1.41:ℝ) = (141:ℕ)/100 by norm_num]
  exact Moment.of_check (d := 5) (m := 100) (step := 4) (pad := 68) (rate := 141)
    (n := 10) (k := 21) (W := Moment.Full.W) (V := Moment.Full.V)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [Moment.denom])
    (by decide) Moment.Full.weights_checked (by decide) Moment.Full.vector_checked

/-- Fourth moment with the real translation retained. -/
theorem fourth_moment : FourthMoment 1.41 := Moment.fourth_of_witness fullWitness

/-- The quadratic estimate in the form needed for the counting theorem. -/
theorem full_quadratic : QuadraticBound ((1.41 / 2.500012) ^ (1/4:ℝ)) :=
  full_quadratic_of_witness fullWitness

/-- The same estimate in the quotient variable of Section 3, with Λ = 6/5. -/
theorem word_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      ‖Wsum w v A B q‖ ≤ C * 2.500012^w * (6/5)^(w-q) *
        ((1.41 / 2.500012) ^ (1/4:ℝ))^(q/2) :=
  Wsum_bound full_quadratic

theorem class_cancellation : ClassCancellation ((1.41 / 2.500012) ^ (1/4:ℝ)) :=
  class_of_quadratic (by positivity) full_quadratic

/-- Theorem 1.2. The class ratio, the suffix lower bound, and the two-block
upper bound all hold uniformly in the integer shift. -/
theorem two_blocks : TwoBlockBounds ∧ blockExponent (3/100) < 0.55635 :=
  ⟨two_blocks_of_cancellation class_cancellation, exponent_lt⟩

/-- Theorem 1.1. Every fixed K and every real cutoff X ≥ 2. -/
theorem counting : CountingBound 0.55635 :=
  counting_of_cancellation class_cancellation

end EvenPowerDigits
