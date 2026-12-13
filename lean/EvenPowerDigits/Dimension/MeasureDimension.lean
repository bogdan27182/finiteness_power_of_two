import EvenPowerDigits.Dimension.Law
import EvenPowerDigits.Dimension.Paper.Results

namespace EvenPowerDigits.Dim.System

noncomputable section

open Filter Finset
open scoped Topology

variable (S : System)

/-- Theorem 5.1 for the Borel law of the random series on ℤ_[p]. -/
theorem digit_dimension :
    Tendsto (fun t : ℕ => -Real.logb S.p (S.m t) / t) atTop
      (𝓝 (min 1 (Real.logb S.p S.D.card / S.e))) ∧
    Tendsto (fun k : ℕ => S.M k ^ (1 / (k:ℝ))) atTop
      (𝓝 (max 1 ((S.D.card:ℝ) / S.p^S.e))) := by
  simpa only [m_eq,P,Nat.cast_pow] using Paper.dimension S

/-- Both limits with the maximum over the ordered digit words written out. -/
theorem word_dimension :
    Tendsto (fun t : ℕ => -Real.logb S.p (S.m t) / t) atTop
      (𝓝 (min 1 (Real.logb S.p S.D.card / S.e))) ∧
    Tendsto (fun n : ℕ =>
      (univ.sup' univ_nonempty (fun x : Level S.p (S.e*n) =>
        ((univ.filter fun w : Fin n → S.D => (↑(value S.base w) : Level S.p (S.e*n)) = x).card:ℝ)))
          ^ (1 / (n:ℝ))) atTop (𝓝 (max 1 ((S.D.card:ℝ) / S.p^S.e))) := by
  simpa only [M_word_count] using S.digit_dimension

end
end EvenPowerDigits.Dim.System
