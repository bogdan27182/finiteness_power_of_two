import EvenPowerDigits.Short

namespace EvenPowerDigits.Effective

noncomputable section

open Finset Real
open scoped Pointwise Classical

/-- A fixed numerical constant for the depth-three estimate. This coarser
upper bound on the fourth root leaves enough room when h = floor(w/100). -/
theorem short_with : QuadraticWith (6/5) 0.9 (2^72) := by
  let g := ((1.54:ℝ) / 2.500012) ^ (1/4:ℝ)
  have he : 1.54 = 2.500012 * g^4 := by
    unfold g
    rw [show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,rpow_inv_natCast_pow (by positivity)
      (by decide),mul_div_cancel₀ _ (by norm_num)]
  have hg : g ≤ 0.9 := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by norm_num)
    norm_num at he ⊢
    linarith only [he]
  have hd : 0 < Moment.fourthConstant 2 := by norm_num [Moment.fourthConstant]
  have hc : 4294967296^3 * Moment.fourthConstant 2 ≤ ((2:ℝ)^72)^4 := by
    norm_num [Moment.fourthConstant]
  have h := quadratic_with_of_coset (by norm_num : (0:ℝ) ≤ 6/5)
    (by unfold g;positivity : 0 < g) he (fun j u => (EvenPowerDigits.word_bounds j u).2)
    hd (by positivity) hc (coset_with (by norm_num) hd (Moment.fourth_with shortWitness))
  intro w q hq hqw V A B hA
  exact (h w q hq hqw V A B hA).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold g;positivity) hg _) (by positivity))

def height (J : ℕ) := J / 2 / 100

variable {l w h v : ℕ}

/-- The factor 2^32 is the loss in the lower bound for a nonempty class. -/
theorem relative_scale (hh : 250 ≤ h) :
    4294967296 * (2 * (81 * (2:ℝ)^72 * 200)) *
      (2 * 1.01 * 3.295 * (6/5)^2 * 0.9^49)^h ≤ 1 := by
  have hc : 2 * (1.01:ℝ) * 3.295 * (6/5)^2 * 0.9^49 ≤ 1/2 := by norm_num
  have hp := (pow_le_pow_left₀ (by positivity) hc h).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (by norm_num)

theorem upper_ratio (hh : 250 ≤ h) (hw : h = w/100) :
    (2.500012:ℝ)^w ≤ 1.01^h * 2.499988^w := by
  rw [← div_le_iff₀ (by positivity),← div_pow]
  have hw' : w ≤ 200*h := by omega
  refine (pow_le_pow_right₀ (by norm_num) hw').trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (show (2.500012/2.499988:ℝ)^200 ≤ 1.01 by norm_num) _

theorem scale (hh : 250 ≤ h) (hw : h = w/100) (hv : v ≤ 2*h) :
    4294967296 * (2 * 3.295^h) *
      (81 * (2:ℝ)^72 * w * 2.500012^w * (6/5)^v * 0.9^((w-v)/2)) ≤ 2.499988^w := by
  have hw' : (w:ℝ) ≤ 200 * 2^h := by
    exact_mod_cast (show w ≤ 200 * 2^h by
      have : h < 2^h := Nat.lt_two_pow_self
      omega)
  have he : (0.9:ℝ)^((w-v)/2) ≤ 0.9^(49*h) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₁ := upper_ratio hh hw
  have h₂ : (6/5:ℝ)^v ≤ (6/5)^(2*h) := pow_le_pow_right₀ (by norm_num) hv
  calc
    _ ≤ 4294967296 * (2 * (3.295:ℝ)^h) * (81 * (2:ℝ)^72 * (200*2^h) *
        (1.01^h * 2.499988^w) * (6/5)^(2*h) * 0.9^(49*h)) := by gcongr
    _ = 4294967296 * (2 * (81 * (2:ℝ)^72 * 200)) *
          (2 * 1.01 * 3.295 * (6/5)^2 * 0.9^49)^h * 2.499988^w := by
      rw [pow_mul (6/5:ℝ),pow_mul (0.9:ℝ)]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (relative_scale hh)

end
end EvenPowerDigits.Effective
