import EvenPowerDigits.Normalized
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace EvenPowerDigits.Appendix

noncomputable section

open Finset Real
open scoped Pointwise Classical

/-! Integer certificates after clearing the rational exponents and bases
in the appendix. The uniform saving at 0.014 also has an independent
proof with an explicit rate in Normalized. -/

theorem clear_powers (n i j k : ℕ)
    (h : 2500012^n * 1001^i * 1410000^j * 5^k < 2499988^n * 1000^i * 2500012^j) :
    (n:ℝ)*log (2.500012/2.499988) + i*log 1.001 +
      j*log (1.41/2.500012) + k*log 5 < 0 := by
  have hc : (2.500012/2.499988:ℝ)^n * 1.001^i * (1.41/2.500012)^j * 5^k < 1 := by
    rw [show (2.500012/2.499988:ℝ) = 2500012/2499988 by norm_num,
      show (1.001:ℝ) = 1001/1000 by norm_num,
      show (1.41/2.500012:ℝ) = 1410000/2500012 by norm_num,
      div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
      div_mul_eq_mul_div,div_lt_one (by positivity)]
    exact_mod_cast h
  have hh := log_neg (by positivity) hc
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hh
  simpa only [Real.log_pow] using hh

theorem normalized_exponents :
    -decayLog (1/3)/log 5 > 0.01440 ∧
    -decayLog 1/log 5 > 0.04447 ∧ decayLog 0.014 < 0 := by
  have h₁ := clear_powers 15000 10000 625 216 (by decide +kernel)
  have h₂ := clear_powers 100000 0 12500 4447 (by decide +kernel)
  have h₃ := clear_powers 4000 3944 7 0 (by decide +kernel)
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at h₁ h₂ h₃
  have h : 0 < log 5 := log_pos (by norm_num)
  simp only [decayLog,gain,Real.log_rpow (by norm_num : (0:ℝ) < 1.41/2.500012),
    gt_iff_lt,lt_div_iff₀ h]
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

theorem strict_rates :
    0.56932 < logb 5 2.499988 ∧ 0.01298 < 3/100 * logb 5 2.007 := by
  have h₁ : (5:ℝ)^14233 < 2.499988^25000 := by
    rw [show (2.499988:ℝ) = 2499988/1000000 by norm_num,div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 5^14233 * 1000000^25000 < 2499988^25000 from by decide +kernel)
  have h₂ : (5:ℝ)^649 < 2.007^1500 := by
    rw [show (2.007:ℝ) = 2007/1000 by norm_num,div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 5^649 * 1000^1500 < 2007^1500 from by decide +kernel)
  have hh := log_lt_log (by positivity) h₁
  have hk := log_lt_log (by positivity) h₂
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hh hk
  rw [Real.logb,Real.logb,← mul_div_assoc,lt_div_iff₀ (log_pos (by norm_num)),
    lt_div_iff₀ (log_pos (by norm_num))]
  exact ⟨by linarith only [hh],by linarith only [hk]⟩

end
end EvenPowerDigits.Appendix
