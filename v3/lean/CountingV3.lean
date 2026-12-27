import CountingV3.Patterns
import CountingV3.Remaining
import CountingV3.Density
import CountingV3.DiscCertificate

/-! Public statements. Their remaining inputs appear explicitly.
No numerical reports are imported. -/
namespace CountingV3.Paper
open Finset Filter
open scoped Classical

/-- The balanced block and the sum over valuations. -/
theorem individual_sum (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G) (hs : Slope.Remaining) : UniformSum :=
  uniform_sum (balanced (block_estimate (level_estimate (Completion.slope_estimates (PairGrid.bounds G (Slope.moments G data w hs))))))

/-- Corollary 6.2, retaining the unrounded exponent. -/
theorem individual_patterns (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G) (hs : Slope.Remaining) : PerPattern :=
  per_pattern (transfer (by norm_num) (by norm_num)) (individual_sum G data w hs)

theorem distinct_patterns (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G) (hs : Slope.Remaining) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      B * X ^ (0.495487:ℝ) ≤ (patterns (2*t 3.82255 X) X).card :=
  diversity (individual_patterns G data w hs)

/-- Theorem 1.1 from finite comparisons and the two prefix estimates in Section 6. -/
theorem counting (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G) (hs : Slope.Remaining) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) :=
  CountingV3.counting (transfer (by norm_num) (by norm_num))
    (individual_sum G data w hs) K

/-- Alternative reduction via the low coefficient classes and affine rows. -/
theorem counting_of_expansion (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G)
    (grid : Projected.SupGrid) {M : ℕ} (hm : 0 < M) {D : ℝ} (hd : 1 ≤ D)
    (h : Projected.Tables M D) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) :=
  counting G data w (Projected.profiles_of_expansion hm data grid hd
    (Projected.assembly hd (Projected.bands_of_tables hd h))) K

/-- Theorem 1.2 from the finite boundary comparisons of Appendix A. -/
theorem most_steps (h : Disc.Certificate) : MostSteps 3.3126 0.492762 0.99993 :=
  CountingV3.most_steps (by norm_num) (by norm_num) (by norm_num)
    (by rw [logR]; linarith only [log5000000.1,log2500001.2]) exception_rate
    (transfer (by norm_num) (by norm_num))
    (averaged_sum (by norm_num) (by norm_num) (by norm_num) (Disc.of_certificate h))

/-- Theorem 1.2 with the union of masks for a fixed number of odd digits. -/
theorem most_steps_sharp (h : Disc.Certificate) : DensityBound 0.492762 :=
  density (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (CountingV3.most_steps (by norm_num) (by norm_num) (by norm_num)
      exponent_most exception_rate (transfer (by norm_num) (by norm_num))
      (averaged_sum (by norm_num) (by norm_num) (by norm_num) (Disc.of_certificate h)))

/-- A fully formalized most-steps bound for any fixed digit budget.
The exceptional set is chosen before the multiplier and the starting point. -/
theorem most_steps_fixed_K : DensityBound 0.497853 :=
  density (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    most_steps_parseval

/-- All digits even in the ordinary decimal expansion, including the leading digit.
There are no analytic or computational hypotheses in this theorem. -/
theorem most_steps_even :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ ε*X ∧
        ∀ a ∈ Icc 1 ⌊X⌋₊, ¬ 5 ∣ a → a ∉ bad → ∀ b : ℤ,
          (((Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
            1 ≤ b + (a:ℤ)*j ∧ ∀ d ∈ (10:ℕ).digits (2^(b+(a:ℤ)*j).toNat), Even d).card:ℝ)
            ≤ A * X ^ (0.497853:ℝ) := by
  obtain ⟨A,hA,h⟩ := most_steps_fixed_K 0
  refine ⟨A,hA,fun ε he => ?_⟩
  filter_upwards [h ε he] with X hx
  obtain ⟨bad,hb,hg⟩ := hx
  refine ⟨bad,hb,fun a ha h₅ hu b => ?_⟩
  simpa [progression,oddCount,List.countP_eq_zero,Nat.not_odd_iff_even] using
    hg a ha h₅ hu 1 (by decide) b

end CountingV3.Paper
