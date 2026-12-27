import EvenPowerDigits.Norm.Bound
import EvenPowerDigits.Higher.Results
import EvenPowerDigits.Spectrum.Classes
import EvenPowerDigits.Effective.Extrema

namespace EvenPowerDigits.Statements

noncomputable section

open Finset Moment Norms Higher
open scoped Pointwise Classical

/-!
These propositions follow the argument of Sections 3 and 4 in order.
They may be instantiated either with the vectors of the appendix or with
the separate witnesses verified by kernel reduction.
-/

theorem full_argument (p : Witness 5 100 1.41) :
    TwoBlockBounds ∧ blockExponent (3/100) < 0.55635 ∧ CountingBound 0.55635 := by
  have hq := elementary_of_vector p (by norm_num : (0:ℝ) < 1.8) Effective.word_upper
  have hs := Spectrum.full_saving hq
  exact ⟨two_blocks_of_saving (fun l τ => (period_bounds l τ).1) suffix_uniform hs,
    exponent_lt,counting_of_blocks (blocks_of_saving suffix_uniform hs)⟩

theorem short_argument (p : Witness 2 40 1.54) :
    blockExponent (1/40) < 0.55851 ∧ CountingBound 0.55851 := by
  have hq := elementary_of_vector p (by norm_num : (0:ℝ) < 1.8) Effective.word_upper
  exact ⟨short_exponent_lt,short_counting_of_blocks
    (blocks_of_saving suffix_uniform (Spectrum.short_saving hq))⟩

def Transfer : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ j : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Hmax j t ≤ C * 1.001^j ∧ Hmax j t ≤ (6/5)^j ∧
    (∑ a ∈ range (5^j), H j a t ^ 4)^((4:ℝ)⁻¹) ≤ D * 1.41^((j:ℝ)/4)

theorem transfer_argument (p : Witness 5 100 1.41) (q : MaxWitness 6 10 1.001) :
    Transfer := by
  have hD := fourthConstant_pos 5
  refine ⟨constant 6,(Norms.fourthConstant 5)^((4:ℝ)⁻¹),constant_pos _,by positivity,
    fun j t ht => ⟨global_max q j t ht,max_elementary j t,?_⟩⟩
  have hh := E_lower (show cell 1 0 t by simpa [cell] using ht) 0 j 0
  exact le_trans (by simpa [fourth,liftAt,H₄] using hh) (global_fourth p j)

def Weighted : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      ‖Wsum w v A B q‖ ≤ C * 2.500012^w * 1.001^(w-q) * gain^(q/2)

def Normalized : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      let R := ‖Wsum w v A B q‖ / (f w v : ℝ)
      (w ≤ 3*q → R ≤ C * 5^(-(0.01440:ℝ)*w)) ∧
      (q = w → R ≤ C * 5^(-(0.04447:ℝ)*w)) ∧
      (7*w ≤ 500*q → R ≤ C * 5^(-(0.000003:ℝ)*w))

def Moments : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s w : ℕ, 1 ≤ w → w ≤ s → ∀ τ : ℤ, ∀ c : ℕ,
    ((suffixClass s w τ c).Nonempty → Formula w s (suffixClass s w τ c) C) ∧
    (∀ X : ℝ, 1 ≤ X → s+w = ⌊Real.logb 5 X⌋₊ → (dyadicClass X s w τ c).Nonempty →
      Formula w s (dyadicClass X s w τ c) C)

theorem moment_argument (p : Witness 5 100 1.41) (q : MaxWitness 6 10 1.001) :
    Weighted ∧ Normalized ∧ Moments := by
  have h := sharp_of_vectors p q (by norm_num : (0:ℝ) < 1.8) Effective.word_upper
  exact ⟨Wsum_bound_at h,normalized_quadratic_of h,higher_moments_of h⟩

/-- Theorems 1.1 and 1.2 by the Hölder and coefficient-group argument. -/
theorem full : TwoBlockBounds ∧ blockExponent (3/100) < 0.55635 ∧ CountingBound 0.55635 :=
  full_argument fullWitness

/-- Remark 4.4. -/
theorem short : blockExponent (1/40) < 0.55851 ∧ CountingBound 0.55851 :=
  short_argument shortWitness

/-- Lemma 3.2 with both norms in their original form. -/
theorem transfer : Transfer := transfer_argument fullWitness Sup.witness

/-- Theorem 3.1 and Corollary 4.5. -/
theorem moments : Weighted ∧ Normalized ∧ Moments := moment_argument fullWitness Sup.witness

end
end EvenPowerDigits.Statements
