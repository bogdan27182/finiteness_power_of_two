module

public import CountingV3
public import CountingV3.ReportRates

public section

open Finset Filter
open scoped Classical

namespace DecimalPowers

/-- For any fixed budget of odd decimal digits, the number of admissible
indices is bounded by a constant times X^0.497853 for all but o(X)
positive steps up to X that are coprime to five. One exceptional set
works for every translate and every multiplier coprime to five. -/
theorem most_steps (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ ε * X ∧
        ∀ a ∈ Icc 1 ⌊X⌋₊, ¬ 5 ∣ a → a ∉ bad →
          ∀ m : ℕ, ¬ 5 ∣ m → ∀ b : ℤ,
            (((Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
              1 ≤ b + (a:ℤ)*j ∧
              ((10:ℕ).digits (m * 2^(b+(a:ℤ)*j).toNat)).countP
                (fun d => decide (Odd d)) ≤ K).card : ℝ) ≤ C * X^(0.497853:ℝ) :=
  CountingV3.Paper.most_steps_fixed_K K

/-- Conditional individual estimate. For each fixed K, at most C X^0.504513
positive exponents up to X have at most K odd decimal digits in 2^n.
The constant may depend on K. The case K = 0 requires every digit to be even. -/
theorem individual (h : CountingV3.Projected.NumericalInputs) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) := by
  obtain ⟨G,hl,w,hp⟩ := CountingV3.Projected.profiles_from_estimates
    (CountingV3.Projected.of_numerical_inputs h)
  exact CountingV3.counting (CountingV3.transfer (by norm_num) (by norm_num))
    (CountingV3.Paper.sum_of_profiles G hl w hp) K

end DecimalPowers
