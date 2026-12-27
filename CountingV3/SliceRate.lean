module

public import CountingV3.PrefixProfile

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {l s r j k w i : ℕ}

def ratio := 2.500001 * √2.56365 * 1.81 * 2.500032 / (3.95541 * 4.7163)
def loss (D E : ℝ) := 2*D*E*D*(2.500001 * √2.56365)

theorem slice_rate (h : l+k = s+r+j) (h₁ : k ≤ j) (h₂ : j ≤ s+r) (h₃ : s+r ≤ j+1)
    (hs : s+w = k) {D E : ℝ} (hd : 1 ≤ D) (he : 1 ≤ E) :
    (2*D*tailCost r j k) * (E*3.95541^s * (D*frontCost s w)) ≤
      loss D E * errorScale l k * ratio^w := by
  let e := s+r-j
  let R : ℝ := 2.500001 * √2.56365
  have hr : 1 ≤ R := by
    have hh : 1 ≤ √2.56365 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    unfold R
    linarith
  have h₀ : R^e ≤ R := (pow_le_pow_right₀ hr (by unfold e; omega : e ≤ 1)).trans
    (by rw [pow_one])
  have ht : errorScale l k = 3.27045^(l-k) * (3.95541*4.7163)^k := by
    rw [errorScale,← Nat.cast_sub (by omega : k ≤ l),exp_add,exp_nat_mul,exp_nat_mul,exp_add,
      exp_log (by norm_num),exp_log (by norm_num),exp_log (by norm_num)]
  have he' : R > 0 := zero_lt_one.trans_le hr
  conv_lhs =>
    rw [tailCost,frontCost,show r-(j-k) = e+w by unfold e; omega,pow_add]
  refine le_trans (b := 2*D*(R*R^w*3.27045^(l-k)) *
      (E*3.95541^s*(D*((1.81*2.500032)^w*4.7163^s)))) ?_ ?_
  · have hh : 2*(j-k) ≤ l-k := by omega
    change 2*D*(R^e*R^w*_)*_ ≤ _
    gcongr
    norm_num
  rw [loss,ht,ratio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  conv_rhs => rw [show (3.95541*4.7163:ℝ)^k = (3.95541*4.7163)^s*(3.95541*4.7163)^w by
    rw [← pow_add,hs]]
  unfold R
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem weight_sum_le (k : ℕ) : ∑ w ∈ range k, ratio^w ≤ 35 := by
  have hp : 0 < ratio := by unfold ratio; positivity
  have hh : ratio < 0.971 := projection_ratio
  have hg := geom_sum_mul ratio k
  have hn : 0 ≤ ∑ w ∈ range k, ratio^w := sum_nonneg fun _ _ => by positivity
  nlinarith only [hg,pow_pos hp k,mul_le_mul_of_nonneg_left hh.le hn]

end
end CountingV3.Projected
