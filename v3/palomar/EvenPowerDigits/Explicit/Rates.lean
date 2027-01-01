module

public import EvenPowerDigits.Explicit.Certificates
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-! Rational bounds for the logarithms in the one-block estimate. -/

namespace EvenPowerDigits.Explicit

open Real Finset

theorem L_pos : 0 < L := by norm_num [L]

theorem C_pos : 0 < C := by norm_num [C]

theorem bounds : L < 2.50000000448 ∧ C < 1.71490 ∧ C * L^2 < 11 := by
  norm_num [C,L]

private theorem lower_log_two : 0.693147180559 < log 2 := by
  have h := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 12
  norm_num [sum_range_succ] at h
  linarith

private theorem upper_log_five_fourths : log (5/4) < 0.223143551315 := by
  have h := Real.log_div_le_sum_range_add (x := 1/9) (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ] at h
  norm_num
  linarith

theorem log_rate : Real.logb 5 L < 0.56932344305 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < L * 2 / 5 from by
    have := L_pos
    positivity)
  rw [Real.log_div (by have := L_pos; positivity) (by norm_num),
      Real.log_mul L_pos.ne' (by norm_num)] at h
  have h₅ := upper_log_five_fourths
  rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num,
    Real.log_pow, Nat.cast_ofNat] at h₅
  rw [Real.logb,div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith only [h,h₅,lower_log_two,bounds.1]

theorem rate : L < (5:ℝ)^(0.56932344305:ℝ) :=
  (Real.logb_lt_iff_lt_rpow (by norm_num) L_pos).mp log_rate

end EvenPowerDigits.Explicit
