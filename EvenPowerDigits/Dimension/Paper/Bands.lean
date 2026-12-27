module

public import EvenPowerDigits.Dimension.Paper.Weights

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable (S : System) {δ : ℝ} {q : ℕ}

theorem moment_band (hq : 2 ≤ q) (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop,
      (S.p:ℝ)^(-(S.τ (order_gt hq)+δ)*t) ≤ S.moment q t ∧
      S.moment q t ≤ (S.p:ℝ)^(-(S.τ (order_gt hq)-δ)*t) := by
  let a := S.τ (order_gt hq)
  have ht := S.moment_limit (order_gt hq)
  filter_upwards [ht.eventually (gt_mem_nhds (show a < a+δ by linarith)),
    ht.eventually (lt_mem_nhds (show a-δ < a by linarith)), eventually_gt_atTop 0] with t hu hl ht
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hm := S.moment_pos q t
  change -logb S.p (S.moment q t) / t < S.τ (order_gt hq)+δ at hu
  change S.τ (order_gt hq)-δ < -logb S.p (S.moment q t) / t at hl
  exact ⟨(le_logb_iff_rpow_le S.prime_gt hm).mp (by linarith only [(div_lt_iff₀ hp).mp hu]),
    (logb_le_iff_le_rpow S.prime_gt hm).mp (by linarith only [(lt_div_iff₀ hp).mp hl])⟩

theorem average_upper (hq : 2 ≤ q) (n M : ℕ) :
    ∑ i, prob S n q i * ratio S n M q i ≤ 1 := by
  refine le_trans (sum_le_sum (g := fun i => prob S n q i) ?_) (prob_total S n q).le
  intro i _
  exact mul_le_of_le_one_right (prob_nonneg _ _ _ _) (ratio_bounds S n M q hq i).2

/-- At scale M=(C-e)n the conditional norm ratio is subexponential on average. -/
theorem average_lower (hq : 2 ≤ q) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (S.p:ℝ)^(-δ*(extraDepth S*n:ℕ)) ≤
      ∑ i, prob S n q i * ratio S n (extraDepth S*n) q i := by
  have hd : (0:ℝ) < extraDepth S := by exact_mod_cast extra_pos S
  have hc : 0 < S.separatedDepth := S.exponent.trans (depth_lt S)
  let a := δ*extraDepth S/(2*S.separatedDepth)
  have ha : 0 < a := by unfold a;positivity
  have he : a*(2*S.separatedDepth) = δ*extraDepth S :=
    div_mul_cancel₀ _ (by positivity)
  have hb := moment_band S hq ha
  filter_upwards [(depth_mono S.exponent).eventually hb, (depth_mono (extra_pos S)).eventually hb,
    (depth_mono hc).eventually hb] with n hl hr hu
  rw [weighted_sum S n _ q hq,depths]
  have hp := zero_lt_one.trans S.prime_gt
  rw [le_div_iff₀ (mul_pos (S.moment_pos _ _) (S.moment_pos _ _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hl.2 hr.2 (S.moment_pos _ _).le
    (by positivity)) (by positivity)).trans (le_trans ?_ hu.1)
  rw [← rpow_add hp,← rpow_add hp]
  have he' : (S.e*n:ℕ) + (extraDepth S*n:ℕ) = S.separatedDepth*n := depths S n
  apply le_of_eq
  congr 1
  have he'' : ((S.e*n:ℕ):ℝ) + (extraDepth S*n:ℕ) = (S.separatedDepth*n:ℕ) := by exact_mod_cast he'
  rw [← he'']
  push_cast at he'' ⊢
  linarith only [congrArg (fun x : ℝ => x*n) he,
    congrArg (fun x : ℝ => 2*a*x) he'']

end
end EvenPowerDigits.Dim.Paper
