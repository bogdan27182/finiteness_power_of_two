import EvenPowerDigits.Interpolation
import EvenPowerDigits.Numerical
import EvenPowerDigits.Decay
import EvenPowerDigits.MomentProof
import EvenPowerDigits.ShortCertificate
import EvenPowerDigits.BlockRates
import EvenPowerDigits.WordParameters

/-! Results for the counts of powers with at most K odd decimal digits. -/

namespace EvenPowerDigits

open Finset

/-- Uniform two-sided estimates for all word lengths and integer residues. -/
theorem word_bounds (j : ℕ) (u : ℤ) :
    (1 / 4294967296 : ℝ) * 2.499988^j ≤ (f j u : ℝ) ∧
    (f j u : ℝ) ≤ 4294967296 * 2.500012^j :=
  Certificate.uniform_words_of_check (v := Certificate.weights) Certificate.checked j u

/-- A complete period of shifted trailing digits, including the unit restriction. -/
theorem period_bounds (l : ℕ) (τ : ℤ) :
    (1 / 4294967296 : ℝ) * 2.499988^l ≤ ((tested l (range (l+1)) τ).card : ℝ) ∧
    ((tested l (range (l+1)) τ).card : ℝ) ≤ 4294967296 * 2.500012^(l+1) :=
  period_bounds_of_check (v := Certificate.weights) Certificate.checked l τ

theorem suffix_uniform : UniformEstimate (fun l => range (l+1)) 2.500012 :=
  suffix_estimate (by norm_num) (by norm_num) (fun j u => (word_bounds j u).2)

/-- The lower bound used in the relative error, for every nonempty class. -/
theorem class_lower {l a : ℕ} {τ : ℤ} (hne : (lowerClass l τ a).Nonempty) :
    (2.499988:ℝ)^((l+1)/2) ≤ 4294967296 * (lowerClass l τ a).card :=
  class_lower_of_words (fun j u => (word_bounds j u).1) hne

/-- Unconditional count for every fixed K and real cutoff X ≥ 2. -/
theorem counting_one_block : CountingBound 0.569327 :=
  suffix_counting_of_check (v := Certificate.weights) Certificate.checked

/-- Remark 4.4 given the short-block sum. -/
theorem short_counting_of_test
    (hs : TestSumBound digitPolynomial shortHeight) : CountingBound 0.55851 :=
  short_counting_of_blocks (blocks_of_saving suffix_uniform
    (saving_of_test short_length digitPolynomial_nonneg digitPolynomial_arc hs))

/-- Theorem 1.1 given the full-block sum. -/
theorem counting_of_test
    (hs : TestSumBound digitPolynomial fullHeight) : CountingBound 0.55635 :=
  counting_of_blocks (blocks_of_saving suffix_uniform
    (saving_of_test full_length digitPolynomial_nonneg digitPolynomial_arc hs))

/-- Remark 4.4 reduced to a bound at a single frequency, at rate ρ = 1.54. -/
theorem short_counting_of_cancellation
    (hs : ClassCancellation ((1.54 / 2.500012) ^ (1/4:ℝ))) : CountingBound 0.55851 :=
  short_counting_of_test (testSum_of_frequency (short_decay.frequency
    (fun j u => (word_bounds j u).1) (ClassCancellation.of_fourth_root
      (by norm_num) (by norm_num) fourth_root_ceilings.2 hs)))

/-- Theorem 1.1 reduced to a bound at a single frequency, at rate ρ = 1.41. -/
theorem counting_of_cancellation
    (hs : ClassCancellation ((1.41 / 2.500012) ^ (1/4:ℝ))) : CountingBound 0.55635 :=
  counting_of_test (testSum_of_frequency (full_decay.frequency
    (fun j u => (word_bounds j u).1) (ClassCancellation.of_fourth_root
      (by norm_num) (by norm_num) fourth_root_ceilings.1 hs)))

/-- The depth-three transfer, using 40 incoming intervals. -/
noncomputable def shortWitness : Moment.Witness 2 40 1.54 := by
  rw [show (1.54:ℝ) = (154:ℕ)/100 by norm_num]
  exact Moment.of_check (d := 2) (m := 40) (step := 10) (pad := 410) (rate := 154)
    (n := 9) (k := 13) (W := Moment.Short.W) (V := Moment.Short.V)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [Moment.denom])
    (by decide) Moment.Short.weights_checked (by decide) Moment.Short.vector_checked

theorem short_quadratic : QuadraticBound ((1.54 / 2.500012) ^ (1/4:ℝ)) :=
  quadratic_of_fourth (by norm_num) (fun j u => (word_bounds j u).2)
    (coset_of_fourth (by norm_num) (Moment.fourth_of_witness shortWitness))

/-- The two-block count at the shorter test length, with no hypotheses. -/
theorem counting_short : CountingBound 0.55851 :=
  short_counting_of_cancellation (class_of_quadratic (by positivity) short_quadratic)

/-- The class ratio and both uniform counts follow from the same cancellation estimate. -/
theorem two_blocks_of_cancellation
    (hs : ClassCancellation ((1.41 / 2.500012) ^ (1/4:ℝ))) : TwoBlockBounds := by
  have hf := full_decay.frequency (fun j u => (word_bounds j u).1)
    (ClassCancellation.of_fourth_root (by norm_num) (by norm_num) fourth_root_ceilings.1 hs)
  exact two_blocks_of_saving (fun l τ => (period_bounds l τ).1) suffix_uniform
    (saving_of_test full_length digitPolynomial_nonneg digitPolynomial_arc (testSum_of_frequency hf))

/-- Quadratic cancellation with the elementary supremum rate used in Section 4. -/
theorem full_quadratic_of_witness (p : Moment.Witness 5 100 1.41) :
    QuadraticBound ((1.41 / 2.500012) ^ (1/4:ℝ)) :=
  quadratic_of_fourth (by norm_num) (fun j u => (word_bounds j u).2)
    (coset_of_fourth (by norm_num) (Moment.fourth_of_witness p))

end EvenPowerDigits
