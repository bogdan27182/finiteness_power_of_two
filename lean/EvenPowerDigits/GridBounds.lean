import EvenPowerDigits.Cosine
import EvenPowerDigits.WeightProof

/-! Rigorous lower bounds at the grid nodes. -/

namespace EvenPowerDigits.Grid

open Real Finset

noncomputable def polyValue (c : ℕ → ℝ) :=
  1 + (∑ i : Fin 8, (coefficient i : ℝ) * c (frequency i)) / 1000

theorem poly_expand (c : ℕ → ℝ) :
    polyValue c = 1 + (1115*c 1 - 364*c 3 + 204*c 5 - 150*c 7 + 180*c 9 +
      131*c 10 - 127*c 20 + 24*c 40)/1000 := by
  simp [polyValue, Fin.sum_univ_succ, frequency, coefficient]
  ring

theorem mass : (∑ i : Fin 8, |(coefficient i:ℝ)|) = 2295 := by
  simp [Fin.sum_univ_succ, coefficient]
  norm_num

theorem poly_close {c d : ℕ → ℝ}
    (h : ∀ i, |c i - d i| ≤ 3 / 1000000) :
    polyValue c - polyValue d ≤ 1 / 10000 := by
  unfold polyValue
  rw [add_sub_add_left_eq_sub, ← sub_div, ← sum_sub_distrib]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr
  calc
    _ ≤ ∑ i : Fin 8, |(coefficient i:ℝ)| * (3/1000000) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact h _)
    _ ≤ _ := by rw [← sum_mul, mass]; norm_num

theorem grid_natural (j : ℕ) (hj : j ≤ 4000) :
    2 * negative (j+3110) + (if onArc j then 4041 else 28) * scale ≤
      2 * positive (j+3110) := by
  have hc := Certificate.allRows_spec grid_checked j (by simp) (by norm_num; omega)
  simpa only [gridTest, Nat.ble_eq] using hc

theorem expanded_integer (r : ℕ) :
    (polyValue (fun k => decode (sample (k*r))) * 1000 + 13) * scale =
      (positive r:ℝ) - negative r := by
  rw [poly_expand, one_mul]
  unfold positive negative decode
  push_cast
  have := scale_pos
  field_simp
  ring

theorem grid_lower (j : ℕ) (hj : j ≤ 4000) :
    (if onArc j then 2.0074 else 0.0009 : ℝ) ≤ digitPolynomial (j / 4000) := by
  let c := fun k : ℕ => decode (sample (k*(j+3110)))
  let d := fun k : ℕ => cos (2 * π * k * ((j:ℝ)/4000 - 89/400))
  have hd : digitPolynomial (j / 4000) = polyValue d := by rfl
  have hp := poly_close (c := c) (d := d) (sample_shift j)
  have he : (polyValue c * 1000 + 13) * scale =
      (positive (j+3110):ℝ) - negative (j+3110) := expanded_integer _
  have hn := grid_natural j hj
  have hs := scale_pos
  rw [hd]
  split <;> rename_i hh
  · rw [if_pos hh] at hn
    have hu := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at hu
    have : 2.0075 ≤ polyValue c := by
      apply le_of_mul_le_mul_right _ hs
      linarith
    linarith
  · rw [if_neg hh] at hn
    have hu := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at hu
    have : 0.001 ≤ polyValue c := by
      apply le_of_mul_le_mul_right _ hs
      linarith
    linarith

end EvenPowerDigits.Grid
