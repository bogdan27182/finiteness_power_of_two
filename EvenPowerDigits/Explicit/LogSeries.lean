module

public import EvenPowerDigits.Explicit.Rates

@[expose] public section


/-! The logarithm remainder used at the end of the appendix. -/

namespace EvenPowerDigits.Explicit

open Finset Real

theorem log_enclosure {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    let z := (x-1)/(x+1)
    let S := 2 * ∑ i ∈ range n, z^(2*i+1)/(2*(i:ℝ)+1)
    0 ≤ log x - S ∧ log x - S ≤ 2*z^(2*n+1)/((2*(n:ℝ)+1)*(1-z^2)) := by
  let z := (x-1)/(x+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz' : z < 1 := (div_lt_one (by linarith : 0 < x+1)).mpr (by linarith)
  have he : (1+z)/(1-z) = x := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    unfold z
    field_simp
    ring
  have hs : HasSum (fun i : ℕ => 2 * (z^(2*i+1)/(2*(i:ℝ)+1))) (log x) := by
    have hh := hasSum_log_sub_log_of_abs_lt_one (show |z| < 1 by rwa [abs_of_nonneg hz])
    rw [← log_div (by linarith) (by linarith),he] at hh
    exact hh.congr_fun (fun i => by ring)
  have ht := (hasSum_nat_add_iff' n).mpr hs
  rw [← mul_sum] at ht
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z) (by nlinarith : z^2 < 1)).mul_left
    (2*z^(2*n+1)/(2*(n:ℝ)+1))
  refine ⟨ht.nonneg (fun _ => by positivity),le_trans (hasSum_le ?_ ht hg) ?_⟩
  · intro i
    rw [show 2*(i+n)+1 = (2*n+1)+2*i by omega,pow_add,pow_mul]
    push_cast
    calc
      _ ≤ 2 * (z^(2*n+1)*(z^2)^i/(2*(n:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by ring
  exact le_of_eq (by simp only [z,div_eq_mul_inv,mul_inv,mul_assoc])

/-- The displayed 100-term formula, including its factor 201. -/
theorem appendix_log {x : ℝ} (hx : 1 ≤ x) :
    let z := (x-1)/(x+1)
    let S := 2 * ∑ i ∈ range 100, z^(2*i+1)/(2*(i:ℝ)+1)
    0 ≤ log x - S ∧ log x - S ≤ 2*z^201/(201*(1-z^2)) := by
  convert log_enclosure hx 100 using 3
  norm_num

set_option maxHeartbeats 1000000 in
theorem log_783 : 3*C/L < log 7.83 := by
  have h := Real.sum_range_le_log_div (x := 683/883) (by norm_num) (by norm_num) 15
  rw [show (1+(683:ℝ)/883)/(1-683/883) = 7.83 by norm_num] at h
  norm_num [sum_range_succ] at h
  unfold C L
  linarith only [h]

theorem exp_783 : exp (3*C/L) < 7.83 :=
  (lt_log_iff_exp_lt (by norm_num)).mp log_783

theorem factor84 : 7.83*C*L^2 < 84 := by norm_num [C,L]

end EvenPowerDigits.Explicit
