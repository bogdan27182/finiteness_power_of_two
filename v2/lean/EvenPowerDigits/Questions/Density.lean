import EvenPowerDigits.Questions.Haar
import EvenPowerDigits.Dimension.Decimal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Section 9 asks whether the largest class has bounded normalized size.
We prove the equivalence with a bounded Radon–Nikodym derivative, keeping
the same bound C in both formulations. -/

namespace EvenPowerDigits.Questions

open Dim MeasureTheory Finset
open scoped ENNReal

noncomputable section

def decimalLaw : Measure ℤ_[2] := five.μ

instance : IsProbabilityMeasure decimalLaw := five.law_probability _

theorem maximal_mass (j : ℕ) :
    univ.sup' univ_nonempty (fun x : Level 2 j => decimalLaw.real (ball j x)) =
      five.M j / (5:ℝ)^j := by
  have he := five.m_multiple j
  rw [show five.e = 1 from rfl,one_mul,show five.D.card = 5 by decide,Nat.cast_ofNat] at he
  exact he

theorem ball_bound (j : ℕ) (C : ℝ) :
    five.M j ≤ C * (5/2)^j ↔
      ∀ x : Level 2 j, decimalLaw.real (ball j x) ≤ C * haar.real (ball j x) := by
  simp only [haar_ball]
  rw [← show five.M j / (5:ℝ)^j ≤ C * (1/2^j) ↔ five.M j ≤ C * (5/2)^j by
    rw [div_le_iff₀ (by positivity),div_pow]
    ring_nf,← maximal_mass,Finset.sup'_le_iff]
  simp

theorem measure_bound {C : ℝ} (hc : 0 ≤ C) :
    (∀ j, five.M j ≤ C * (5/2)^j) ↔ decimalLaw ≤ ENNReal.ofReal C • haar := by
  let ν := ENNReal.ofReal C • haar
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [show ν = _ from rfl,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
        exact ENNReal.ofReal_lt_top⟩
  have he (j : ℕ) (x : Level 2 j) :
      decimalLaw.real (ball j x) ≤ C * haar.real (ball j x) ↔
        decimalLaw (ball j x) ≤ ν (ball j x) := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top decimalLaw _) (measure_ne_top ν _)]
    simp only [ν,Measure.real_def,Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  constructor
  · intro h
    exact le_of_balls (ν := ν) fun j x => (he j x).mp ((ball_bound j C).mp (h j) x)
  intro h j
  exact (ball_bound j C).mpr fun x => (he j x).mpr (h _)

theorem density_bound {C : ℝ} (hc : 0 ≤ C) :
    (∀ j, five.M j ≤ C * (5/2)^j) ↔
      decimalLaw ≪ haar ∧ ∀ᵐ z ∂haar, decimalLaw.rnDeriv haar z ≤ ENNReal.ofReal C := by
  rw [measure_bound hc]
  constructor
  · intro h
    refine ⟨Measure.absolutelyContinuous_of_le_smul h,?_⟩
    change decimalLaw.rnDeriv haar ≤ᵐ[haar] fun _ => ENNReal.ofReal C
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (decimalLaw.measurable_rnDeriv haar)
    intro A _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (h A)
  rintro ⟨h,hc'⟩ A
  rw [Measure.smul_apply,smul_eq_mul,← Measure.setLIntegral_rnDeriv h,
    ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae hc')

theorem bounded_density :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ j, five.M j ≤ C * (5/2)^j) ↔
      decimalLaw ≪ haar ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂haar, decimalLaw.rnDeriv haar z ≤ ENNReal.ofReal C := by
  constructor
  · rintro ⟨C,hc,h⟩
    obtain ⟨ha,hb⟩ := (density_bound hc).mp h
    exact ⟨ha,C,hc,hb⟩
  rintro ⟨ha,C,hc,hb⟩
  exact ⟨C,hc,(density_bound hc).mpr ⟨ha,hb⟩⟩

end
end EvenPowerDigits.Questions
