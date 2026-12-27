import EvenPowerDigits.Appendix.Logarithms

namespace EvenPowerDigits.Appendix

noncomputable section

open Finset Real Explicit
open scoped Pointwise Classical

open Logarithms

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem partial_five : 1.60943791243 < S (2/3) 100 := by
  convert lower 2 (by decide : 0 < 3) (by decide : 0 < 100000000000)
    (p := 160943791243) (by decide +kernel) using 1 <;> norm_num

theorem partial_783 : 2.05796 < S (683/883) 100 := by
  convert lower 683 (by decide : 0 < 883) (by decide : 0 < 100000)
    (p := 205796) (by decide +kernel) using 1 <;> norm_num

theorem partial_L : S (346573448271000/808671377920128) 100 < 0.916290733669 := by
  convert upper 346573448271000 (by decide : 0 < 808671377920128)
    (by decide : 0 < 1000000000000) (p := 916290733669)
    (by decide +kernel) using 1 <;> norm_num

theorem tail_L :
    let z := (346573448271000:ℝ)/808671377920128
    2*z^201/(201*(1-z^2)) < 0.000000000001 := by
  intro z
  have he : z ≤ 1/2 := by norm_num [z]
  have hz : 0 ≤ z := by norm_num [z]
  have ht := pow_le_pow_left₀ hz he 201
  have hw := pow_le_pow_left₀ hz he 2
  rw [div_lt_iff₀ (by norm_num [z] : 0 < 201*(1-z^2))]
  linarith only [ht,hw]

theorem three_logs :
    1.60943791243 < log 5 ∧ log L < 0.91629073367 ∧ 2.05796 < log 7.83 := by
  have hh (x : ℝ) (hx : 1 ≤ x) :
      S ((x-1)/(x+1)) 100 ≤ log x := sub_nonneg.mp (appendix_log hx).1
  refine ⟨partial_five.trans_le ?_,?_,partial_783.trans_le ?_⟩
  · rw [show (2:ℝ)/3 = (5-1)/(5+1) by norm_num]
    exact hh 5 (by norm_num)
  · let z := (346573448271000:ℝ)/808671377920128
    have hz : (L-1)/(L+1) = z := by norm_num [L,z]
    have h : log L - S z 100 ≤ 2*z^201/(201*(1-z^2)) := by
      rw [← hz]
      exact (appendix_log (by norm_num [L] : 1 ≤ L)).2
    have he : S z 100 < 0.916290733669 := partial_L
    linarith only [he,h.trans_lt tail_L]
  rw [show (683:ℝ)/883 = (7.83-1)/(7.83+1) by norm_num]
  exact hh 7.83 (by norm_num)

/-- Both comparisons from the 100-term formula alone. -/
theorem logarithm_checks : Real.logb 5 L < 0.56932344305 ∧ 3*C/L < log 7.83 := by
  obtain ⟨h₁,h₂,h₃⟩ := three_logs
  constructor
  · rw [Real.logb,div_lt_iff₀ (by linarith : 0 < log 5)]
    linarith only [h₁,h₂]
  exact lt_trans (by norm_num [C,L]) h₃

end
end EvenPowerDigits.Appendix
