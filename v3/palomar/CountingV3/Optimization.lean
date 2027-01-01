module

public import CountingV3.Scales

@[expose] public section


/-! Section 4. A dual certificate bounds the piecewise linear objective everywhere,
including the corner at which the last block changes estimates. -/
namespace CountingV3
noncomputable section
open Real

def score (b u v y δ : ℝ) : ℝ :=
  3.82255 * log b + 2*(y/v - (log b - log 4.17643)) -
  (1+δ)*(log b - log 3.95541) - (1-1/u)*y +
  min 0 (y/v - (3.82255-3-δ)*(log b - log 4.17643))

/-- The nonnegative block fraction is large enough to control the projected term. -/
def feasible (u y δ : ℝ) : Prop :=
  0 ≤ y ∧ 0 ≤ δ ∧ log 3.95541 - log 3.27045 ≤
    δ * (log 4.7163 - log 3.27045) + (1-1/u-1/2)*y

def fraction (u y : ℝ) := max 0
  ((log 3.95541 - log 3.27045 - (1-1/u-1/2)*y)/(log 4.7163 - log 3.27045))

theorem fraction_feasible {y : ℝ} (hy : 0 ≤ y) (u : ℝ) :
    feasible u y (fraction u y) := by
  have hw : 0 < log 4.7163 - log 3.27045 := by linarith only [log4716300.1,log3270450.2]
  exact ⟨hy,le_max_left _ _,sub_le_iff_le_add.mp ((div_le_iff₀ hw).mp (le_max_right _ _))⟩

private theorem dual {b u v y δ : ℝ} (f : feasible u y δ)
    (w m : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : 0 ≤ m)
    (hy : (2+w)/v + m*(1-1/u-1/2) ≤ 1-1/u)
    (hd : w*(log b - log 4.17643) + m*(log 4.7163 - log 3.27045) ≤ log b - log 3.95541)
    (hC : 3.82255*log b - (2+w*(3.82255-3))*(log b - log 4.17643)
      - (log b - log 3.95541) - m*(log 3.95541 - log 3.27045)
      < log (R 3.82255) - 0.000004) :
    score b u v y δ < log (R 3.82255) - 0.000004 := by
  have hmin (z : ℝ) : min 0 z ≤ w*z := by
    rcases le_total z 0 with hz|hz
    · rw [min_eq_right hz]
      exact le_trans (one_mul z).symm.le (mul_le_mul_of_nonpos_right hw' hz)
    · rw [min_eq_left hz]
      exact mul_nonneg hw hz
  obtain ⟨hy₀,hd₀,hf⟩ := f
  unfold score
  have h := hmin (y/v - (3.82255-3-δ)*(log b - log 4.17643))
  simp only [div_eq_mul_inv] at hy hf h ⊢
  linarith only [mul_le_mul_of_nonneg_right hy hy₀,mul_le_mul_of_nonneg_right hd hd₀,
    mul_le_mul_of_nonneg_left hf hm,hC,h]

def satisfies (b u v : ℝ) : Prop := ∀ y δ : ℝ, feasible u y δ →
  score b u v y δ < log (R 3.82255) - 0.000004

theorem row1 : satisfies 4.431 5.0668 3.2034 := by
  intro y δ h
  apply dual h 0.3207544 0.2582988 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith only [log4431000.1, log4176430.1, log4716300.2, log3270450.1, log3955410.2]
  · rw [logR]
    linarith only [log4431000.2, log4176430.2, log3955410.2, log3270450.2,
      log2500001.1, log5000000.2]

theorem row2 : satisfies 4.452 4.9151 3.2756 := by
  intro y δ h
  apply dual h 0.3556578 0.2609794 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith only [log4452000.1, log4176430.1, log4716300.2, log3270450.1, log3955410.2]
  · rw [logR]
    linarith only [log4452000.2, log4176430.2, log3955410.2, log3270450.2,
      log2500001.1, log5000000.2]

theorem row3 : satisfies 4.479 4.7379 3.3702 := by
  intro y δ h
  apply dual h 0.4032241 0.2625336 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith only [log4479000.1, log4176430.1, log4716300.2, log3270450.1, log3955410.2]
  · rw [logR]
    linarith only [log4479000.2, log4176430.2, log3955410.2, log3270450.2,
      log2500001.1, log5000000.2]

theorem row4 : satisfies 4.552 4.3391 3.5728 := by
  intro y δ h
  apply dual h 0.4911109 0.2682154 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith only [log4552000.1, log4176430.1, log4716300.2, log3270450.1, log3955410.2]
  · rw [logR]
    linarith only [log4552000.2, log4176430.2, log3955410.2, log3270450.2,
      log2500001.1, log5000000.2]

theorem row5 : satisfies 4.6696 3.86797 3.82626 := by
  intro y δ h
  apply dual h 0.5821112 0.2759263 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith only [log4669600.1, log4176430.1, log4716300.2, log3270450.1, log3955410.2]
  · rw [logR]
    linarith only [log4669600.2, log4176430.2, log3955410.2, log3270450.2,
      log2500001.1, log5000000.2]

/-- Margin left for the sum over valuations. -/
theorem valuation_ratio :
    3*2.500001 * (4.6696:ℝ)^((3.82255:ℝ)-1) / (5*R 3.82255) < 0.528 := by
  have hr := posR 3.82255
  rw [div_lt_iff₀ (by positivity),show (0.528:ℝ)*(5 * R 3.82255) =
      2.64 * R 3.82255 by ring]
  rw [← div_lt_iff₀' (by norm_num : (0:ℝ) < 2.64)]
  have he : 3*2.500001 / (2.64:ℝ) ≤ 2.840911 := by norm_num
  rw [mul_div_right_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
  apply (log_lt_log_iff (by positivity) hr).mp
  rw [log_mul (by norm_num) (by positivity),log_rpow (by norm_num),logR]
  linarith only [log2840911.2,log4669600.2,log2500001.1,log5000000.2]

end
end CountingV3
