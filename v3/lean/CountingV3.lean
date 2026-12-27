import CountingV3.Patterns
import CountingV3.SlopeMoments
import CountingV3.Density
import CountingV3.DiscCertificate

/-! Public statements. Their remaining inputs appear explicitly.
No numerical reports are imported. -/
namespace CountingV3.Paper
open Finset Filter
open scoped Classical

/-- All input tables for the individual estimate. Once the block and
mesh sizes and their entries are given, each comparison ranges over
a finite set. No table is supplied as a Lean axiom. -/
def IndividualCertificates : Prop :=
  ∃ G : PairGrid.Classes, Slope.LiftData ∧ Weighted.Data G ∧
    Projected.SupGrid ∧ Projected.Sample.Certificate

theorem sum_of_profiles (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G)
    (h : ∃ D : ℝ, 1 ≤ D ∧ Projected.Profiles D) : UniformSum :=
  uniform_sum (balanced (block_estimate (level_estimate
    (Completion.slope_estimates (PairGrid.bounds G (Slope.moments G data w h))))))

/-- The balanced block and the sum over valuations. -/
theorem individual_sum (h : IndividualCertificates) : UniformSum := by
  obtain ⟨G,data,w,grid,sample⟩ := h
  exact sum_of_profiles G data w (Projected.Sample.profiles_from_samples data grid sample)

/-- Corollary 6.2, retaining the unrounded exponent. -/
theorem individual_patterns (h : IndividualCertificates) : PerPattern :=
  per_pattern (transfer (by norm_num) (by norm_num)) (individual_sum h)

theorem distinct_patterns (h : IndividualCertificates) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      B * X ^ (0.495487:ℝ) ≤ (patterns (2*t 3.82255 X) X).card :=
  diversity (individual_patterns h)

/-- Theorem 1.1 from the finite tests. -/
theorem counting (h : IndividualCertificates) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) :=
  CountingV3.counting (transfer (by norm_num) (by norm_num)) (individual_sum h) K

/-- Step one and no odd digit, in the ordinary decimal expansion. -/
theorem counting_even (h : IndividualCertificates) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ∀ d ∈ (10:ℕ).digits (2^n), Even d).card : ℝ)
        ≤ C * X^(0.504513:ℝ) := by
  obtain ⟨C,hC,hc⟩ := counting h 0
  refine ⟨C,hC,fun X hx => ?_⟩
  have he : ((Icc 1 ⌊X⌋₊).filter fun n =>
      ∀ d ∈ (10:ℕ).digits (2^n), Even d) = ((Icc 1 ⌊X⌋₊).filter fun n =>
      ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ 0) := by
    ext n
    simp [List.countP_eq_zero,Nat.not_odd_iff_even]
  rw [he]
  exact hc X hx

open EvenPowerDigits.Statements in
/-- Uniform in the step, multiplier and translation, with any fixed digit budget. -/
theorem individual_steps (h : IndividualCertificates) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a m : ℕ, ∀ b : ℤ,
      1 ≤ a → ¬ 5 ∣ a → ¬ 5 ∣ m →
      ((progression K X a m b).card:ℝ) ≤ C * X^(0.504513:ℝ) := by
  obtain ⟨A,hA,hp⟩ := individual_patterns h
  refine ⟨2^K*A,by positivity,?_⟩
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    log_loss (p := 3.82255) (e := 0.504513-0.504512581) (by norm_num) (by norm_num) K]
    with X hx hX hl
  intro a m b ha ha' hm
  let s := 2*t 3.82255 X
  have hpos : 0 < X := by linarith
  have hb : ((families s K).card:ℝ) ≤ 2^K * X ^ (0.504513-0.504512581:ℝ) :=
    le_trans (by exact_mod_cast family_bound s K) hl
  have hg : ∀ T ∈ families s K, ((hits s X a m b T).card : ℝ) ≤ A*X^(0.504512581:ℝ) :=
    fun T ht => hx T (mem_powerset.mp (mem_filter.mp ht).1) a m b ha ha' hm
  refine (prog_le hg).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  rw [Real.rpow_sub hpos]
  exact le_of_eq (by field_simp)

/-- Proposition 1.3, uniform in every integer translate. -/
theorem individual_steps_even (h : IndividualCertificates) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℕ, ∀ b : ℤ, 1 ≤ a → ¬ 5 ∣ a →
      (((Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
        1 ≤ b + (a:ℤ)*j ∧ ∀ d ∈ (10:ℕ).digits (2^(b+(a:ℤ)*j).toNat), Even d).card:ℝ)
        ≤ C * X ^ (0.504513:ℝ) := by
  obtain ⟨C,hC,hc⟩ := individual_steps h 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with X hx
  intro a b ha ha'
  simpa [progression,oddCount,List.countP_eq_zero,Nat.not_odd_iff_even] using
    hx a 1 b ha ha' (by decide)

/-- Alternative entry point with the joint coefficient tables supplied directly. -/
theorem counting_of_expansion (G : PairGrid.Classes) (data : Slope.LiftData) (w : Weighted.Data G)
    (grid : Projected.SupGrid) {M : ℕ} (hm : 0 < M) {D : ℝ} (hd : 1 ≤ D)
    (h : Projected.Tables M D) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) :=
  CountingV3.counting (transfer (by norm_num) (by norm_num))
    (sum_of_profiles G data w (Projected.profiles_of_expansion hm data grid hd
      (Projected.assembly hd (Projected.bands_of_tables hd h)))) K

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
