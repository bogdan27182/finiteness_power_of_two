import EvenPowerDigits.Explicit.Weighted
import EvenPowerDigits.Explicit.LogSeries

/-! The numerical factor 7.83 in the weighted transfer proof. -/

namespace EvenPowerDigits.Explicit

open Finset Real
open scoped Classical

variable {j : ℕ}

theorem growth_cost (hj : 0 < j) :
    (L + 3*C*(1/j:ℝ))^j ≤ exp (3*C/L) * L^j := by
  have hp := L_pos
  have hc := C_pos
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  let a := (3*C/L)/(j:ℝ)
  have he : L + 3*C*(1/j:ℝ) = (a+1)*L := by
    unfold a
    field_simp
    ring
  have ha : (j:ℝ)*a = 3*C/L := by unfold a; field_simp
  rw [he,mul_pow,← ha,exp_nat_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold a; positivity) (Real.add_one_le_exp a) _) (by positivity)

theorem weighted {v : Array ℕ} (h : checkVector v = true) (hj : 0 < j) (K : ℕ) (u : ℤ) :
    ((exceptional j u K).card : ℝ) ≤ (j:ℝ)^K * C * (L + 3*C*(1/j:ℝ))^j ∧
    (j:ℝ)^K * C * (L + 3*C*(1/j:ℝ))^j < 7.83 * (j:ℝ)^K * C * L^j := by
  have hp := L_pos
  have hc := C_pos
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hz : (0:ℝ) ≤ 1/j := by positivity
  have hm := (mass_lower j K u hz ((div_le_iff₀ (by positivity)).mpr (by simpa))).trans
    (mass_upper h hz j u)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hm
  constructor
  · calc
      _ ≤ V v u * (L + 3*C*(1/j:ℝ))^j * (j:ℝ)^K := by simpa only [one_div] using hm
      _ ≤ C * (L + 3*C*(1/j:ℝ))^j * (j:ℝ)^K := by
        gcongr
        exact (V_bounds h u).2
      _ = _ := by ring
  · calc
      _ ≤ (j:ℝ)^K * C * (exp (3*C/L)*L^j) :=
        mul_le_mul_of_nonneg_left (growth_cost hj) (by positivity)
      _ < (j:ℝ)^K * C * (7.83*L^j) := by gcongr; exact exp_783
      _ = _ := by ring

end EvenPowerDigits.Explicit
