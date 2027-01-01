module

public import EvenPowerDigits.Appendix.Taylor
public import AppendixCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section


namespace EvenPowerDigits.Appendix

open Real

theorem denominator_eq (n : ℕ) :
    denominator n = base^(2*n) * (2*n).factorial := by
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    rw [denominator,ih,show 2*(n+1) = 2*n+1+1 by omega,
      Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),pow_succ,pow_succ,factor]
    ring

theorem denominator_pos (n : ℕ) : 0 < (denominator n:ℝ) := by
  rw [denominator_eq]
  have hb : 0 < base := by decide
  positivity

theorem numerator_eq (z n : ℕ) :
    (numerator z n:ℝ) / denominator n = series n ((z:ℝ)/base) := by
  have hb : (0:ℝ) < base := by norm_num [base]
  induction n with
  | zero => simp [numerator,denominator,series]
  | succ n ih =>
    have hd := denominator_pos n
    have hf : 0 < (factor n:ℝ) := by unfold factor; push_cast; positivity
    rw [numerator,series_succ,← ih,Int.cast_add,add_div,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,Int.cast_neg,Int.cast_pow,Int.cast_natCast]
    congr 1
    · rw [denominator, Nat.cast_mul,mul_div_mul_right _ _ hf.ne']
    · rw [denominator_eq,Nat.cast_mul,Nat.cast_pow,div_pow,← neg_div,div_pow,← pow_mul]
      ring

noncomputable def angle (j : ℕ) := 2 * π₀ * half j / 4000

theorem arg_eq (j : ℕ) : (arg j:ℝ) / base = angle j := by
  norm_num [angle,arg,base,π₀]
  ring

theorem sample_eq (j : ℕ) : C j = ⌊(S:ℝ) * series 12 (angle j)⌋ := by
  rw [← arg_eq,← numerator_eq,← mul_div_assoc,← Int.cast_natCast S,← Int.cast_mul,
    Int.floor_div_natCast, Int.floor_intCast]
  rfl

theorem half_le (j : ℕ) : (half j:ℝ) ≤ 2000 := by
  exact_mod_cast (show half j ≤ 2000 by simp only [half,min_le_iff]; omega)

theorem angle_le (j : ℕ) : 0 ≤ angle j ∧ angle j ≤ π₀ := by
  have h := half_le j
  unfold angle π₀
  constructor
  · positivity
  · linarith

theorem mirror (j : ℕ) : cos (2*π*j/4000) = cos (2*π*half j/4000) := by
  let r := j % 4000
  have hr : r < 4000 := Nat.mod_lt _ (by decide)
  have hj : (r:ℝ) + 4000 * (↑(j / 4000) : ℝ) = j := by
    exact_mod_cast Nat.mod_add_div j 4000
  rw [show 2*π*j/4000 = 2*π*r/4000 + ↑(j/4000:ℕ)*(2*π) by
    linear_combination -(π/2000)*hj, cos_add_nat_mul_two_pi]
  change cos (2*π*r/4000) = cos (2*π*(min r (4000-r):ℕ)/4000)
  rcases le_total r (4000-r) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub hr.le]
    push_cast
    rw [show 2*π*(4000-r)/4000 = 2*π-2*π*r/4000 by ring, cos_two_pi_sub]

theorem angular_error (j : ℕ) : |cos (angle j) - cos (2*π*j/4000)| < 1 / 10^11 := by
  rw [mirror]
  apply lt_of_le_of_lt (abs_cos_sub_cos_le _ _)
  rw [angle,show 2*π₀*half j/4000 - 2*π*half j/4000 = (π₀ - π)*(half j/2000) by ring]
  obtain ⟨hl,hu⟩ := pi_bounds
  rw [abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hl.le (by linarith [half_le j])) hu

theorem series_error (j : ℕ) : |series 12 (angle j) - cos (2*π*j/4000)| < 1 / S := by
  obtain ⟨hl,hu⟩ := angle_le j
  have h := (taylor_error hl).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hl hu 26) (by positivity))
  rw [abs_sub_comm] at h
  exact lt_of_le_of_lt (abs_sub_le _ (cos (angle j)) _)
    ((add_lt_add_of_le_of_lt h (angular_error j)).trans
      (by norm_num [S,π₀,Nat.factorial]))

theorem C_error (j : ℕ) : |(C j:ℝ) - S*cos (2*π*j/4000)| < 2 := by
  have hs : (0:ℝ) < S := by norm_num [S]
  have h := (lt_div_iff₀ hs).mp (series_error j)
  rw [mul_comm,← abs_of_pos hs,← abs_mul,mul_sub] at h
  rw [sample_eq]
  have hf := Int.floor_le ((S:ℝ) * series 12 (angle j))
  have hg := Int.lt_floor_add_one ((S:ℝ) * series 12 (angle j))
  rw [abs_lt] at h ⊢
  constructor <;> linarith

theorem C_shift (j k : ℕ) :
    |(C (k*(j+3110)):ℝ) - S*cos (2 * π * k * ((j:ℝ)/4000 - 89/400))| < 2 := by
  have h := C_error (k*(j+3110))
  rw [show 2*π*(↑(k*(j+3110):ℕ):ℝ)/4000 =
      2*π*k*((j:ℝ)/4000 - 89/400) + k*(2*π) by push_cast; ring,
    cos_add_nat_mul_two_pi] at h
  exact h

end EvenPowerDigits.Appendix
