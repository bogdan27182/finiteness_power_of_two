import EvenPowerDigits.Decay
import EvenPowerDigits.Phi

namespace EvenPowerDigits.Spectrum

open Real Filter
open scoped Topology

private theorem pair_abs (a b : ℝ) :
    |a+b| + |a-b| = 2 * max |a| |b| := by
  simp only [abs_eq_max_neg, max_add,add_max,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf
  simp only [max_assoc,max_comm,max_left_comm]

theorem phi_identity (x : ℝ) :
    |phi x| + |phi (x+1/2)| =
      2/5 * max |4*cos (2*π*x)^2-1| (2*|cos (2*π*x)|) := by
  rw [phi_poly,phi_poly,show 2*π*(x+1/2) = 2*π*x+π by ring,cos_add_pi]
  generalize cos (2*π*x) = c
  rw [abs_div,abs_div,← add_div,
    show 4*c^2+2*c-1 = (4*c^2-1)+2*c by ring,
    show 4*(-c)^2+2*(-c)-1 = (4*c^2-1)-2*c by ring,pair_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 5)]
  ring

noncomputable def gain (ρ : ℝ) := (ρ/2.500012)^(1/4:ℝ)
noncomputable def ratio (ρ : ℝ) := (6/5)^2/(3.295*gain ρ)
noncomputable def decay (ρ η : ℝ) := 2.500012/2.499988 * 3.295^η * (ρ/2.500012)^(1/8:ℝ)

theorem gain_pow {ρ : ℝ} (hρ : 0 < ρ) : gain ρ ^ 4 = ρ/2.500012 := by
  rw [gain,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem decay_pow {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    decay ρ (j/200) ^ 200 = (2.500012/2.499988)^200 * 3.295^j * (ρ/2.500012)^25 := by
  rw [decay,mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3.295),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ ρ/2.500012)]
  simp only [Nat.cast_ofNat]
  rw [div_mul_cancel₀ _ (by norm_num : (200:ℝ) ≠ 0),Real.rpow_natCast,
    show (1/8:ℝ)*200 = (25:ℕ) by norm_num,Real.rpow_natCast]

theorem decay_criterion {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ}
    (h₁ : (6/5:ℝ)^8 * 2.500012 < 3.295^4 * ρ)
    (h₂ : (2.500012/2.499988:ℝ)^200 * 3.295^j * (ρ/2.500012)^25 < 1) :
    ratio ρ < 1 ∧ decay ρ (j/200) < 1 := by
  constructor
  · have hg : 0 < gain ρ := by unfold gain; positivity
    rw [ratio,div_lt_iff₀ (by positivity),one_mul]
    apply lt_of_pow_lt_pow_left₀ (n := 4) (by positivity)
    rw [← pow_mul,mul_pow,gain_pow hρ,← mul_div_assoc,lt_div_iff₀ (by norm_num)]
    exact h₁
  · apply lt_of_pow_lt_pow_left₀ (n := 200) (by norm_num)
    rwa [one_pow,decay_pow hρ]

theorem full_rates : ratio 1.41 < 1 ∧ decay 1.41 (3/50) < 1 := by
  rw [show (3/50:ℝ) = (12:ℕ)/200 by norm_num]
  exact decay_criterion (by norm_num) geometric_rate_real error_rate_real

theorem short_rates : ratio 1.54 < 1 ∧ decay 1.54 (1/20) < 1 := by
  rw [show (1/20:ℝ) = (10:ℕ)/200 by norm_num]
  exact decay_criterion (by norm_num) (by norm_num) (by norm_num)

theorem vanishing {ρ η : ℝ} (hρ : 0 < ρ) (hd : decay ρ η < 1) :
    Tendsto (fun w : ℕ => w * decay ρ η ^ w) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by unfold decay; positivity) hd

end EvenPowerDigits.Spectrum
