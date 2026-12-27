import CountingV3.BlockMoment

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
set_option exponentiation.threshold 800 in
theorem low_rate : contraction 5.634 4.7163 4.15 3.5 1.96 < 1 := by
  apply lt_of_not_ge
  intro hh
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 140
  rw [one_pow,contraction,mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (4.15-2+2*4.15/3.5:ℝ)*(↑(140:ℕ)) = ↑(633:ℕ) by norm_num,
    Real.rpow_natCast] at ht
  norm_num at ht

def LowCore := A.Core univ 5.634 2.9809 1.96

theorem low_growth (M : ℕ) (hm : 0 < M) (data : LiftData) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Alphabet), A.m = M → A.LowCore →
      ∀ s, M ∣ s → ∀ x, N 4.15 (A.Y univ s x) ≤ C*4.7163^s := by
  obtain ⟨C,hC,h⟩ := Y_uniform hm (by norm_num) (by norm_num) (by norm_num)
    mass_tests.2.2.2.1 (by norm_num) data (by norm_num) low_rate
  refine ⟨C,hC,fun A ha hA s hs x => ?_⟩
  subst M
  exact h A rfl hA s hs x
end Alphabet

end
end CountingV3.Weighted
