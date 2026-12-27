module

public import CountingV3.SampleCertificate

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Combine the two slope moments with the projected estimate. -/

theorem moments (G : PairGrid.Classes) (data : LiftData) (w : Weighted.Data G)
    (h : ∃ D : ℝ, 1 ≤ D ∧ Projected.Profiles D) : PairGrid.Moments G := by
  obtain ⟨B,hB,hO⟩ := ordinary_uniform G data
  obtain ⟨D,hD,hBmax⟩ := Weighted.maximal_uniform G data w
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨A,hA,hf⟩ := Projected.factors G data hL h
  refine ⟨max A (max B D),hA.trans (le_max_left ..),0,fun l hl i => ?_⟩
  simp only [pow_zero,mul_one]
  refine ⟨hO i l _ ((le_max_left ..).trans (le_max_right ..)),
    hBmax i l _ ((le_max_right ..).trans (le_max_right ..)),?_⟩
  apply Projected.quadratic_of_factors hl
  intro k hk hk' a b e h₁ h₂ h₃ J C hc x
  have ha : 0 ≤ A := le_trans (by positivity) ((G.grid 0).1.trans hA)
  exact (hf l k hk hk' a b e h₁ h₂ h₃ J C hc x).trans
    (pow_le_pow_left₀ (mul_nonneg ha (exp_pos _).le)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le) 2)

end
end CountingV3.Slope
