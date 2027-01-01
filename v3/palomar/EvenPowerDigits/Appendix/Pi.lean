module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


namespace EvenPowerDigits.Appendix

open Real Finset

noncomputable def π₀ : ℝ := 3.14159265359

noncomputable def alternating (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (-1:ℝ)^j * x^(2*j+1) / (2*(j:ℝ)+1)

theorem alternating_zero (n : ℕ) : alternating n 0 = 0 := by
  simp [alternating,zero_pow]

theorem alternating_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => arctan y - alternating n y) ((-x^2)^n / (1+x^2)) x := by
  have ht (j : ℕ) : HasDerivAt (fun y : ℝ => (-1:ℝ)^j * y^(2*j+1) / (2*(j:ℝ)+1))
      ((-x^2)^j) x := by
    have hh := (((hasDerivAt_id' x).pow (2*j+1)).const_mul ((-1:ℝ)^j)).div_const (2*(j:ℝ)+1)
    convert hh using 1 <;> try rfl
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    rw [pow_mul]
    ring
  have h := (hasDerivAt_arctan x).sub
    (HasDerivAt.fun_sum (u := range n) (fun j _ => ht j))
  convert h using 1 <;> try rfl
  have ha := geom_sum_mul_neg (-x^2) n
  field_simp
  linarith

theorem alternating_bounds {x : ℝ} (hx : 0 ≤ x) :
    alternating 12 x ≤ arctan x ∧ arctan x ≤ alternating 13 x := by
  have ha := monotone_of_hasDerivAt_nonneg (alternating_deriv 12) (fun y =>
    div_nonneg (Even.pow_nonneg (by decide : Even 12) _) (by positivity)) hx
  have hb := antitone_of_hasDerivAt_nonpos (alternating_deriv 13) (fun y =>
    div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide : Odd 13)
      (neg_nonpos.mpr (sq_nonneg _))) (by positivity)) hx
  simp only [arctan_zero,alternating_zero,sub_zero] at ha hb
  exact ⟨sub_nonneg.mp ha,sub_nonpos.mp hb⟩

theorem machin : π = 16 * arctan (1/5) - 4 * arctan (1/239) := by
  rw [one_div,one_div]
  linarith [four_mul_arctan_inv_5_sub_arctan_inv_239]

set_option maxHeartbeats 1500000 in
theorem pi_bounds : 0 < π₀ - π ∧ π₀ - π < 1 / 10^11 := by
  obtain ⟨a,b⟩ := alternating_bounds (show (0:ℝ) ≤ 1/5 by norm_num)
  obtain ⟨c,d⟩ := alternating_bounds (show (0:ℝ) ≤ 1/239 by norm_num)
  norm_num [alternating,Finset.sum_range_succ] at a b c d
  rw [machin,π₀]
  constructor <;> linarith

end EvenPowerDigits.Appendix
