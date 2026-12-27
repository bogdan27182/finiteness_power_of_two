module

public import EvenPowerDigits.Appendix.Pi
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section


namespace EvenPowerDigits.Appendix

open Real Set Finset

noncomputable def series (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), (-x^2)^k / ((2*k).factorial : ℝ)

theorem series_succ (n : ℕ) (x : ℝ) :
    series (n+1) x = series n x + (-x^2)^(n+1) / ((2*(n+1)).factorial : ℝ) := by
  exact sum_range_succ _ _

theorem taylor_cos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    taylorWithinEval cos (2*n+1) (Icc 0 x) 0 x = series n x := by
  have hoff (k : ℕ) :
      taylorWithinEval cos (2*k+1) (Icc 0 x) 0 x =
        taylorWithinEval cos (2*k) (Icc 0 x) 0 x := by
    rw [taylorWithinEval_succ,iteratedDerivWithin_cos_Icc _ hx (left_mem_Icc.mpr hx.le),
      iteratedDeriv_odd_cos]
    simp
  induction n with
  | zero =>
    rw [hoff,taylor_within_zero_eval]
    simp [series]
  | succ k ih =>
    rw [hoff,show 2*(k+1) = 2*k+1+1 by omega,taylorWithinEval_succ,ih,series_succ,
      iteratedDerivWithin_cos_Icc _ hx (left_mem_Icc.mpr hx.le),
      show 2*k+1+1 = 2*(k+1) by omega,iteratedDeriv_even_cos]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,cos_zero,mul_one,
      smul_eq_mul,sub_zero]
    rw [pow_mul,show 2*(k+1) = 2*k+1+1 by omega, Nat.factorial_succ (2*k+1)]
    push_cast
    ring

theorem taylor_error {x : ℝ} (hx : 0 ≤ x) :
    |cos x - series 12 x| ≤ x^26 / (Nat.factorial 26 : ℝ) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [series,Finset.sum_range_succ]
  have hu : UniqueDiffOn ℝ (uIcc 0 x) := by rw [uIcc_of_le hx.le]; exact uniqueDiffOn_Icc hx
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 25 cos (uIcc 0 x)) (uIoo 0 x) :=
    ((contDiff_cos (n := 26)).contDiffOn.differentiableOn_iteratedDerivWithin
      (by norm_num) hu).mono uIoo_subset_uIcc_self
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange hx.ne contDiff_cos.contDiffOn hd
  rw [uIcc_of_le hx.le,taylor_cos hx 12,sub_zero,iteratedDerivWithin_cos_Icc _ hx
    (by rw [uIoo_of_lt hx] at hy; exact Ioo_subset_Icc_self hy)] at he
  rw [he,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^(25+1)),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ Nat.factorial (25+1))]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (abs_iteratedDeriv_cos_le_one _ _)) (by positivity)

end EvenPowerDigits.Appendix
