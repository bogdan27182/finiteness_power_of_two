module

public import CountingV3.ThirdMoment

@[expose] public section

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

theorem one_le_fiveRate : 1 ≤ fiveRate := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by norm_num))
      (by norm_num)) (Real.one_le_rpow (by norm_num) (by norm_num))

def LowCore := A.Core univ fiveRate 2.9809 1.826952 3

theorem low_growth (M : ℕ) (hm : 0 < M) (data : LiftData) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Alphabet), A.m = M → A.LowCore →
      ∀ s, M ∣ s → ∀ x, N 4.15 (A.Y univ s x) ≤ C*4.7163^s := by
  obtain ⟨C,hC,h⟩ := Third.Y_uniform hm (by norm_num) (by norm_num) (by norm_num)
    mass_tests.2.2.2.1 one_le_fiveRate data (by norm_num) low_contraction
  refine ⟨C,hC,fun A ha hA s hs x => ?_⟩
  subst M
  exact h A rfl hA s hs x
end Alphabet

end
end CountingV3.Weighted
