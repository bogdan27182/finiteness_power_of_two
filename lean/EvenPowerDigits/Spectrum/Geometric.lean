import EvenPowerDigits.Spectrum.Error

namespace EvenPowerDigits.Spectrum

open Real Finset

variable {ρ : ℝ} {w v h : ℕ}

noncomputable def slope (ρ : ℝ) := (ρ/2.500012)^(1/8:ℝ)

theorem slope_pos (hρ : 0 < ρ) : 0 < slope ρ := by unfold slope; positivity

theorem gain_eq (hρ : 0 < ρ) : gain ρ = slope ρ ^ 2 := by
  rw [slope,← Real.rpow_mul_natCast (by positivity),gain]
  norm_num

theorem slope_small (hρ : 0 < ρ) (hr : ρ ≤ 2.500012) : slope ρ ≤ 1 :=
  Real.rpow_le_one (by positivity) ((div_le_one (by norm_num)).mpr hr) (by norm_num)

theorem one_term (hρ : 0 < ρ) (hr : ρ ≤ 2.500012) (i : ℕ) (w : ℕ) (hv : v ≤ 2*i+1) :
    (6/5:ℝ)^v * gain ρ ^ ((w-v)/2) ≤
      ((6/5)/gain ρ) * slope ρ ^ w * ((6/5)^2/gain ρ)^i := by
  have hs := slope_pos hρ
  have hg : 0 < gain ρ := by rw [gain_eq hρ]; positivity
  have ht := pow_le_pow_of_le_one hs.le (slope_small hρ hr)
    (show w ≤ 2*((w-v)/2+i+1) by omega)
  rw [pow_mul,← gain_eq hρ] at ht
  calc
    _ ≤ (6/5:ℝ)^(2*i+1) * gain ρ ^ ((w-v)/2) := by gcongr; norm_num
    _ ≤ _ := by
      rw [div_pow _ (gain ρ) i,← pow_mul]
      rw [pow_succ (gain ρ),pow_add] at ht
      rw [pow_succ _ (2*i)]
      field_simp
      linarith only [ht]

theorem mass_term (hρ : 0 < ρ) (i : Fin h) (w : ℕ) :
    (3.295-1)*3.295^(h-i.val-1) *
      (((6/5)/gain ρ) * slope ρ ^ w * ((6/5)^2/gain ρ)^i.val) ≤
      (6/5)/gain ρ * 3.295^h * slope ρ ^ w * ratio ρ ^ i.val := by
  have hg : 0 < gain ρ := by unfold gain; positivity
  have hs := slope_pos hρ
  have hi : h-i.val-1+1 = h-i.val := by omega
  have hm : (3.295-1:ℝ)*3.295^(h-i.val-1) ≤ 3.295^(h-i.val) := by
    conv => rhs; rw [← hi,pow_succ]
    rw [mul_comm]
    gcongr
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  apply le_of_eq
  rw [ratio,div_pow _ (gain ρ) i.val,div_pow _ (3.295*gain ρ) i.val,mul_pow (3.295:ℝ) (gain ρ),
    show (3.295:ℝ)^h = 3.295^(h-i.val)*3.295^i.val by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]]
  field_simp

theorem geometric (hρ : 0 < ρ) (hr : ratio ρ < 1) (h : ℕ) :
    ∑ i : Fin h, ratio ρ ^ i.val ≤ 1 / (1 - ratio ρ) := by
  have hp : 0 ≤ ratio ρ := by unfold ratio gain; positivity
  rw [Fin.sum_univ_eq_sum_range (fun i => ratio ρ ^ i) h,
    geom_sum_eq hr.ne,show (ratio ρ ^ h - 1)/(ratio ρ-1) =
      (1-ratio ρ ^ h)/(1-ratio ρ) by rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hp h]) (by linarith)

end EvenPowerDigits.Spectrum
