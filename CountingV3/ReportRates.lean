module

public import CountingV3.AliasHolder

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

/-- The Hölder rate with the guarded third moment before rounding. -/
def aliasRate : ℝ := ((5*5.011372:ℝ)*2.671^2)^(1/3:ℝ)

theorem alias_cube : aliasRate^3 = (5*5.011372:ℝ)*2.671^2 := by
  rw [aliasRate,← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,Real.rpow_one]

theorem alias_lt : aliasRate < Alphabet.fiveRate := by
  apply lt_of_pow_lt_pow_left₀ 3 (zero_le_one.trans Alphabet.one_le_fiveRate)
  rw [alias_cube,Alphabet.fiveRate,mul_pow,mul_pow,
    ← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,show (2/3:ℝ)*↑(3:ℕ) = 2 by norm_num,
    Real.rpow_one,Real.rpow_two]
  norm_num

theorem of_five_inputs (h : FiveInputs) : FiveEstimate := by
  obtain ⟨B,H,d,hB,hH,hH',hd,hd',h⟩ := h
  have ht : 0 ≤ aliasRate := by unfold aliasRate; positivity
  refine ⟨B,H,d,aliasRate,hH,lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    (hH'.trans_lt (by norm_num)), hd,lt_of_pow_lt_pow_left₀ 15 (by norm_num)
    (hd'.trans_lt (by norm_num)),ht,alias_lt,fun m hm h₅ => ?_⟩
  obtain ⟨hp,F,hf,h₁,h₂,h₃⟩ := h m hm h₅
  refine ⟨F,hf,h₁,h₂,fun a ha c x => ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  refine (F.alias_bound c x a ha).trans ?_
  have hu : 0 ≤ ∑ z, F.total m c z ^ (1.5:ℝ) :=
    sum_nonneg fun z _ => rpow_nonneg (F.total_nn ..) _
  have hv : 0 ≤ ∑ z, phi m x z ^ 3 := sum_nonneg fun z _ => pow_nonneg (pos ..) _
  refine (mul_le_mul (pow_le_pow_left₀ hu (h₃ c) 2) (hp x) hv (sq_nonneg _)).trans ?_
  rw [mul_pow B (2.671^m),mul_pow B (aliasRate^m),← pow_mul aliasRate,
    Nat.mul_comm m 3,pow_mul aliasRate,alias_cube,
    mul_pow (5*5.011372:ℝ),← pow_mul (2.671:ℝ),← pow_mul (2.671:ℝ),Nat.mul_comm m 2]
  exact le_of_eq (by ring)

theorem reported_bounds {b u v : ℝ} (h : listed b u v) :
    0 ≤ reported b ∧ reported b < rowBound b := by
  rcases h with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;>
    norm_num [reported,rowBound]

theorem of_six_inputs {S : PairGrid.Class} {b u v : ℝ} (ht : listed b u v)
    (h : SixInputs S b) : SixEstimate S (rowBound b) := by
  obtain ⟨B,H,d,hH,hH',hd,hd',h⟩ := h
  exact ⟨B,H,d,reported b,hH,lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    (hH'.trans_lt (by norm_num)),hd,lt_of_pow_lt_pow_left₀ 21 (by norm_num)
    (hd'.trans_lt (by norm_num)),(reported_bounds ht).1,(reported_bounds ht).2,h⟩

theorem of_numerical_inputs (h : NumericalInputs) : PaperEstimates := by
  obtain ⟨hl,hz,hd,h₅,hc,G,h₆⟩ := h
  exact ⟨hl,hz,hd,of_five_inputs h₅,hc,G,fun i => of_six_inputs (G.params i) (h₆ i)⟩

end
end CountingV3.Projected
