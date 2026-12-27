module

public import EvenPowerDigits.WeightProof

@[expose] public section


namespace EvenPowerDigits

/-- A rational intermediate exponent keeps the integer comparison small. -/
theorem suffix_rate : (2.500012 : ℝ) < (5:ℝ)^(0.569327:ℝ) := by
  have cmp : (2.500012 : ℝ)^1767 < (5:ℝ)^1006 := by
    have hc : (2500012:ℕ)^1767 < 5^1006 * 1000000^1767 := by decide +kernel
    rw [show (2.500012:ℝ) = 2500012 / 1000000 by norm_num,
      div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hc
  have h := Real.log_lt_log (by positivity) cmp
  rw [Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5)]
  apply (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  linarith only [h, Real.log_pos (by norm_num : (1:ℝ)<5)]

theorem suffix_counting_of_check {v : ℕ → ℕ}
    (hc : Certificate.allRows (Certificate.test v 524288 314573 2499988 2500012 1000000)
      20 0 = true) : CountingBound 0.569327 :=
  counting_of_f_upper (by norm_num) (by norm_num)
    (fun j u => (Certificate.uniform_words_of_check hc j u).2) (by norm_num) suffix_rate

end EvenPowerDigits
