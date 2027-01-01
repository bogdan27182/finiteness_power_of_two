module

public import EvenPowerDigits.Samples
public import EvenPowerDigits.Polynomial

@[expose] public section


/-! Rounding and analytic error for the natural-number cosine table. -/

namespace EvenPowerDigits.Grid

open Real

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

noncomputable def decode (v : ℕ) := (v:ℝ) / scale - 1

theorem decode_abs {v : ℕ} (h : v ≤ 2 * scale) : |decode v| ≤ 1 := by
  have hh : (v:ℝ) ≤ 2 * (scale:ℝ) := by exact_mod_cast h
  have := scale_pos
  unfold decode
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem step_bounds {v : ℕ} (h : v ≤ 2 * scale) :
    step v ≤ 2*scale ∧ |decode (step v) - (2 * decode v ^ 2 - 1)| ≤ 1 / (scale:ℝ) := by
  let d := (v - scale) + (scale - v)
  have hd : d ≤ scale := by unfold d; omega
  have hs : 0 < scale := by decide
  have hsq : (d:ℝ)^2 = ((v:ℝ) - scale)^2 := by
    rcases le_total scale v with h1|h1
    · simp only [d, Nat.sub_eq_zero_of_le h1, add_zero, Nat.cast_sub h1]
    · simp only [d, Nat.sub_eq_zero_of_le h1, zero_add, Nat.cast_sub h1]
      ring
  have h0 : step v * scale ≤ 2*d^2 := Nat.div_mul_le_self _ _
  have h1 : 2*d^2 ≤ step v * scale + scale := by
    have := Nat.div_add_mod (2*d^2) scale
    have := Nat.mod_lt (2*d^2) hs
    change 2*d^2 ≤ (2*d^2 / scale) * scale + scale
    rw [mul_comm _ scale]
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hs
    exact h0.trans (by nlinarith [Nat.pow_le_pow_left hd 2])
  · have h0' : (step v:ℝ)*scale ≤ 2*(d:ℝ)^2 := by exact_mod_cast h0
    have h1' : 2*(d:ℝ)^2 ≤ (step v:ℝ)*scale + scale := by exact_mod_cast h1
    rw [hsq] at h0' h1'
    have hpos := scale_pos
    unfold decode
    rw [abs_le]
    constructor <;> field_simp <;> linarith

/-- After n doublings the error is at most 4^n times the initial
error plus the accumulated rounding allowance. -/
theorem iter_error (a : ℕ) (ha : a ≤ 8000000000) (n : ℕ) :
    iterate a n ≤ 2 * scale ∧
    |decode (iterate a n) - cos (2^n * ((a:ℝ) / (2000000000 * 16384)))| + 1 / (scale:ℝ)
      ≤ (4:ℝ)^n / 2000000000000000 := by
  induction n with
  | zero =>
    have hv : a^2 ≤ 2*scale :=
      (Nat.pow_le_pow_left ha 2).trans (by decide)
    refine ⟨Nat.sub_le _ _, ?_⟩
    let x := (a:ℝ)/(2000000000 * 16384)
    have hx : |x| ≤ 1 / (16384/4) := by
      have ha' : (a:ℝ) ≤ 8000000000 := by exact_mod_cast ha
      unfold x
      rw [abs_of_nonneg (by positivity)]
      linarith
    have he := (Real.cos_bound (hx.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx 4) (by norm_num))
    have hdec : decode (iterate a 0) = 1 - x^2 / 2 := by
      rw [iterate, decode, Nat.cast_sub hv]
      unfold scale x
      push_cast
      ring
    rw [hdec, pow_zero, one_mul, abs_sub_comm, pow_zero]
    have hscale : 1 / (scale:ℝ) ≤ 1 / 10^26 := by norm_num [scale]
    change |cos x - _| + _ ≤ _
    linarith
  | succ n ih =>
    let x := 2^n * ((a:ℝ) / (2000000000 * 16384))
    let y := decode (iterate a n)
    have hy : |y| ≤ 1 := decode_abs ih.1
    obtain ⟨hv,hr⟩ := step_bounds ih.1
    have hdiff : |2*y^2-1 - (2*cos x^2-1)| ≤ 4 * |y-cos x| := by
      have hs := (abs_add_le y (cos x)).trans (add_le_add hy (abs_cos_le_one x))
      rw [show 2*y^2-1 - (2*cos x^2-1) = 2*(y+cos x)*(y-cos x) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [iterate, pow_succ' (2:ℝ), mul_assoc, cos_two_mul, pow_succ' (4:ℝ)]
    refine ⟨hv,?_⟩
    have hh := (abs_sub_le (decode (step (iterate a n))) (2*y^2-1) (2*cos x^2-1)).trans
      (add_le_add hr hdiff)
    have hn := ih.2
    change |y - cos x| + _ ≤ _ at hn
    change |decode (step (iterate a n)) - (2*cos x^2-1)| + _ ≤ _
    linarith [show 0 < 1 / (scale:ℝ) from one_div_pos.mpr scale_pos]

theorem cosine_error (a : ℕ) (ha : a ≤ 8000000000) :
    |decode (iterate a 14) - cos ((a:ℝ) / 2000000000)| ≤ 3 / 20000000 := by
  have hh := (iter_error a ha 14).2
  rw [show (2:ℝ)^14 * ((a:ℝ) / (2000000000 * 16384)) = (a:ℝ) / 2000000000 by ring] at hh
  linarith [show 0 < 1 / (scale:ℝ) from one_div_pos.mpr scale_pos]

/-- Bracket π by signs on the two sides of the first cosine zero.
This keeps the argument independent of a floating-point value of π. -/
theorem pi_bounds : 3.141592 ≤ π ∧ π ≤ 3.141593 := by
  have hl : 20000000 * scale + 3 * scale < 20000000 * iterate 3141592000 14 := by
    decide +kernel
  have hr : 20000000 * iterate 3141593000 14 + 3 * scale < 20000000 * scale := by
    decide +kernel
  have hl' : 20000000 * (scale:ℝ) + 3 * scale < 20000000 * (iterate 3141592000 14 : ℝ) :=
    by exact_mod_cast hl
  have hr' : 20000000 * (iterate 3141593000 14 : ℝ) + 3 * scale < 20000000 * scale :=
    by exact_mod_cast hr
  have hpos := scale_pos
  have hl0 : 3 / 20000000 < decode (iterate 3141592000 14) := by
    unfold decode
    field_simp
    linarith
  have hr0 : decode (iterate 3141593000 14) < -(3 / 20000000) := by
    unfold decode
    field_simp
    linarith
  have hleft := (abs_le.mp (cosine_error 3141592000 (by decide))).2
  have hright := (abs_le.mp (cosine_error 3141593000 (by decide))).1
  norm_num only [Nat.cast_ofNat] at hleft hright
  constructor
  · by_contra! h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2)
      (by linarith [Real.two_le_pi] : (3141592000:ℝ)/2000000000 ≤ π) (by linarith)
    rw [Real.cos_pi_div_two] at this
    linarith
  · by_contra! h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 3141593000/2000000000)
      (by linarith [Real.two_le_pi] : π/2 ≤ π) (by linarith)
    rw [Real.cos_pi_div_two] at this
    linarith

theorem cosine_close {x y : ℝ} (hd : |x - y| ≤ 1/1000000) :
    |cos x - cos y| ≤ 1/500000 := by
  let t := (x-y)/2
  have ht : |t| ≤ 1/2000000 := by
    unfold t
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have ht' : |t| ≤ 1 := ht.trans (by norm_num)
  have he := (Real.sin_bound ht').trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 5) (by norm_num))
  have h3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  rw [← abs_pow] at h3
  have hs : |sin t| ≤ 1/1000000 := by
    rw [abs_le] at ht he h3 ⊢
    constructor <;> linarith
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by norm_num : (0:ℝ)≤2))
    hs (abs_nonneg _) (by norm_num)).trans (by norm_num)


theorem sample_error (j : ℕ) :
    |decode (sample j) - cos (2 * π * j / 4000)| ≤ 3 / 1000000 := by
  let r := j % 4000
  let b := min r (4000-r)
  have hr : r < 4000 := Nat.mod_lt _ (by decide)
  have hb : b ≤ 2000 := by dsimp [b]; omega
  have he := cosine_error (3141592*b) (by omega)
  have hb' : (b:ℝ) ≤ 2000 := by exact_mod_cast hb
  have hdx : |((3141592*b:ℕ):ℝ) / 2000000000 - 2*π*b / 4000| ≤ 1/1000000 := by
    push_cast
    obtain ⟨hl,hu⟩ := pi_bounds
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) b)]
  have heq : cos (2*π*j/4000) = cos (2*π*b/4000) := by
    have hj : (r:ℝ) + 4000 * (↑(j / 4000) : ℝ) = j := by
      exact_mod_cast Nat.mod_add_div j 4000
    rw [show 2*π*j/4000 = 2*π*r/4000 + ↑(j/4000:ℕ)*(2*π) by
      linear_combination -(π/2000)*hj, cos_add_nat_mul_two_pi]
    unfold b
    rcases le_total r (4000-r) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.cast_sub hr.le]
      push_cast
      rw [show 2*π*(4000-r)/4000 = 2*π-2*π*r/4000 by ring, cos_two_pi_sub]
  rw [heq]
  exact (abs_sub_le _ _ _).trans ((add_le_add he (cosine_close hdx)).trans (by norm_num))

theorem sample_shift (j k : ℕ) :
    |decode (sample (k*(j+3110))) -
      cos (2 * π * k * ((j:ℝ)/4000 - 89/400))| ≤ 3 / 1000000 := by
  have h := sample_error (k*(j+3110))
  rw [show 2*π*(↑(k*(j+3110):ℕ):ℝ)/4000 =
      2*π*k*((j:ℝ)/4000 - 89/400) + k*(2*π) by push_cast; ring,
    cos_add_nat_mul_two_pi] at h
  exact h

end EvenPowerDigits.Grid
