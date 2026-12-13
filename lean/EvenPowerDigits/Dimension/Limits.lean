import EvenPowerDigits.Dimension.Prelim
import EvenPowerDigits.Dimension.Strict

/-! The dimension limits from the direct energy decay proof. -/

namespace EvenPowerDigits.Dim
namespace System

open Real Filter
open scoped Topology

variable (S : System)

theorem σ_eq : S.σ = S.star := by
  have he : (0:ℝ) < S.e := by exact_mod_cast S.exponent
  have hp := S.prime_log
  have hP : log S.P = S.e * log S.p := by rw [P,Nat.cast_pow,log_pow]
  unfold σ star logb
  rw [ν_eq,hP,div_div,div_div]
  rcases le_total (log S.D.card) ((S.e:ℝ) * log S.p) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),sub_zero,min_eq_right]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [max_eq_right (sub_nonneg.mpr h),min_eq_left]
  · field_simp
    ring
  exact (one_le_div (by positivity)).mpr (by linarith)

/-- Theorem 5.1, with the largest mass computed on the residue tree. -/
theorem dimension :
    Tendsto (fun t : ℕ => -logb S.p (S.maxMass t) / t) atTop
      (𝓝 (min 1 (logb S.p S.D.card / S.e))) ∧
    Tendsto (fun k : ℕ => S.M k ^ (1 / (k:ℝ))) atTop
      (𝓝 (max 1 ((S.D.card:ℝ)/S.P))) :=
  ⟨by simpa only [S.σ_eq,star] using S.max_limit,S.largest_class⟩

end System
end EvenPowerDigits.Dim
