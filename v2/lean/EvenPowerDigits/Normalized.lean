import EvenPowerDigits.SharpQuadratic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Endpoint comparisons for the normalized quadratic estimate. -/

namespace EvenPowerDigits

open Finset Real

theorem gain_pos : 0 < gain := by unfold gain; positivity

theorem log_gain : Real.log gain ≤ -0.57270/4 := by
  have hh := Real.sum_range_le_log_div (x := (2.500012 - 1.41) / (2.500012 + 1.41))
    (by norm_num) (by norm_num) 6
  have he : Real.log (2.500012 / 1.41) ≥ 0.57270 := by
    norm_num [sum_range_succ] at hh ⊢
    linarith
  rw [gain,Real.log_rpow (by norm_num),Real.log_div (by norm_num) (by norm_num)]
  rw [Real.log_div (by norm_num) (by norm_num)] at he
  linarith

theorem log_five_upper : Real.log 5 ≤ 1.60944 := by
  have hh := Real.log_div_le_sum_range_add (x := 2/3) (by norm_num) (by norm_num) 18
  norm_num [sum_range_succ] at hh
  linarith

noncomputable def decayLog (x : ℝ) :=
  Real.log (2.500012/2.499988) + (1-x) * Real.log 1.001 + x/2 * Real.log gain

theorem decayLog_anti : StrictAnti decayLog := by
  intro x y hxy
  unfold decayLog
  have h := Real.log_pos (by norm_num : (1:ℝ) < 1.001)
  nlinarith only [mul_pos (sub_pos.mpr hxy) h,
    mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (show Real.log gain < 0 by linarith [log_gain])]

theorem decay_endpoints :
    decayLog (1/3) < -0.01440 * Real.log 5 ∧
    decayLog 1 < -0.04447 * Real.log 5 ∧
    decayLog 0.014 < -0.000003 * Real.log 5 := by
  have hs := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.500012/2.499988)
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.001)
  unfold decayLog
  refine ⟨?_,?_,?_⟩ <;> linarith only [hs,ht,log_gain,log_five_upper]

theorem normalized_rate {w q : ℕ} (hqw : q ≤ w) {x δ : ℝ}
    (hx : x*w ≤ q) (hδ : decayLog x ≤ -δ * Real.log 5) :
    2.500012^w * 1.001^(w-q) * gain^(q/2) ≤
      (1 / gain) * 2.499988^w * (5:ℝ)^(-δ * w) := by
  have hg := gain_pos
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by norm_num) hg.ne', Real.log_one, Real.log_rpow (by norm_num)]
  simp only [Real.log_pow,Nat.cast_sub hqw]
  unfold decayLog at hδ
  rw [Real.log_div (by norm_num) (by norm_num)] at hδ
  have h₀ := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg w)
  have h₁ := mul_le_mul_of_nonneg_right hx (Real.log_pos (by norm_num : (1:ℝ)<1.001)).le
  have hf : (q:ℝ) ≤ 2*((q/2:ℕ):ℝ)+2 := by exact_mod_cast (show q ≤ 2*(q/2)+2 by omega)
  have h₂ := mul_le_mul_of_nonpos_right (hx.trans hf) (show Real.log gain ≤ 0 by
    linarith [log_gain])
  linarith only [h₀,h₁,h₂]

/-- The two normalized conclusions of Theorem 3.1 and the further
exponential saving down to q/w = 0.014. -/
theorem normalized_quadratic_of (hbound : QuadraticAt 1.001 gain) :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      let R := ‖Wsum w v A B q‖ / (f w v : ℝ)
      (w ≤ 3*q → R ≤ C * 5^(-(0.01440:ℝ)*w)) ∧
      (q = w → R ≤ C * 5^(-(0.04447:ℝ)*w)) ∧
      (7*w ≤ 500*q → R ≤ C * 5^(-(0.000003:ℝ)*w)) := by
  obtain ⟨C,hC,h⟩ := Wsum_bound_at hbound
  have hg := gain_pos
  refine ⟨C * (1/gain) * 4294967296,by positivity,?_⟩
  intro w v hv A B hA q hq hqw R
  have hl := (word_bounds w v).1
  have hf : 0 < (f w v : ℝ) := lt_of_lt_of_le (by positivity) hl
  have he {x δ : ℝ} (hx : x*w ≤ q) (hδ : decayLog x ≤ -δ * Real.log 5) :
      R ≤ C * (1/gain) * 4294967296 * 5^(-δ*w) := by
    unfold R
    rw [div_le_iff₀ hf]
    refine (h w v hv A B hA q hq hqw).trans ?_
    rw [mul_assoc C, mul_assoc C]
    refine (mul_le_mul_of_nonneg_left (normalized_rate hqw hx hδ) hC.le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity))
    ring
  refine ⟨fun h => he (x := 1/3) ?_ decay_endpoints.1.le,fun h => he (x := 1) ?_
    decay_endpoints.2.1.le,fun h => he (x := 0.014) ?_ decay_endpoints.2.2.le⟩
  · linarith only [show (w:ℝ) ≤ 3*q by exact_mod_cast h]
  · simp [h]
  · linarith only [show 7*(w:ℝ) ≤ 500*q by exact_mod_cast h]

theorem normalized_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      let R := ‖Wsum w v A B q‖ / (f w v : ℝ)
      (w ≤ 3*q → R ≤ C * 5^(-(0.01440:ℝ)*w)) ∧
      (q = w → R ≤ C * 5^(-(0.04447:ℝ)*w)) ∧
      (7*w ≤ 500*q → R ≤ C * 5^(-(0.000003:ℝ)*w)) :=
  normalized_quadratic_of sharp_quadratic

end EvenPowerDigits
