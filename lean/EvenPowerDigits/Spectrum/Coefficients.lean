import EvenPowerDigits.Harmonic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace EvenPowerDigits.Spectrum

open Real Finset

/-- Distance to the nearest integer. -/
noncomputable def near (x : ℝ) := |x - round x|

noncomputable def bound (Q : ℕ) (x : ℝ) :=
  if near x = 0 then 1 else min 1 (1/(2*Q*near x))

theorem near_le (x : ℝ) (z : ℤ) : near x ≤ |x-z| := round_le x z

theorem near_small {x : ℝ} (hx : |x| ≤ 1/2) : near x = |x| := by
  rcases (abs_le.mp hx).2.eq_or_lt with rfl|h
  · norm_num [near,round_eq]
  rw [near,round_eq_zero_iff.mpr ⟨(abs_le.mp hx).1,h⟩,Int.cast_zero,sub_zero]

theorem near_sub (x : ℝ) (z : ℤ) : near (x-z) = near x := by
  rw [near,near,round_sub_intCast,Int.cast_sub]
  congr 1
  ring

theorem chord (x : ℝ) : 4*near x ≤ ‖e x - 1‖ := by
  let t := x - round x
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : e x = e t := by simp [t,e_sub]
  have h := mul_abs_le_abs_sin (x := π*t) (by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left ht pi_pos.le])
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at h
  rw [he,e,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, show 2*π*t/2 = π*t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4*|t| ≤ _
  linarith only [h]

theorem bound_le_one (Q : ℕ) (x : ℝ) : bound Q x ≤ 1 := by
  unfold bound
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem normalized {T Q : ℕ} (hT : T ≤ Q) (hQ : 0 < Q) (x : ℝ) :
    ‖dirichlet T x‖/(Q:ℝ) ≤ bound Q x := by
  have hp : (0:ℝ) < Q := by positivity
  have ht : ‖dirichlet T x‖/(Q:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact (dirichlet_le T _).trans (by exact_mod_cast hT)
  unfold bound
  split
  · exact ht
  rename_i hx
  have hd : 0 < near x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
  have he := (mul_le_mul_of_nonneg_left (chord x) (norm_nonneg _)).trans (dirichlet_geom T x)
  refine le_min ht ?_
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

noncomputable def coefficient (Q T : ℕ) (s a : ℤ) (β : ℝ) : ℂ :=
  (Q:ℂ)⁻¹ * ∑ t ∈ range T, e ((β - a/Q) * (s+t : ℝ))

theorem coefficient_bound {T Q : ℕ} (hT : T ≤ Q) (hQ : 0 < Q) (s a : ℤ) (β : ℝ) :
    ‖coefficient Q T s a β‖ ≤ bound Q (β-a/Q) := by
  unfold coefficient
  simp_rw [mul_add,e_add,← mul_sum]
  rw [norm_mul,norm_mul,norm_e,one_mul,norm_inv,Complex.norm_natCast,← div_eq_inv_mul]
  exact normalized hT hQ _

end EvenPowerDigits.Spectrum
