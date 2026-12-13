import EvenPowerDigits.Dimension.PadicConvolution
import EvenPowerDigits.Dimension.Prelim

namespace EvenPowerDigits.Dim.System

noncomputable section

open Finset MeasureTheory Real Filter
open scoped ENNReal Topology

variable (S : System) {q : ℝ}

/-- Lemma 5.3(d), on ordered tuples rather than their integer images. -/
theorem word_separation (n : ℕ) :
    Function.Injective (fun w : Fin n → S.D =>
      (value S.base w : Level S.p (S.separatedDepth*n))) := by
  have hw (w : Fin n → S.D) : value S.base w ∈ S.words n := by
    rw [words,← value_words S.base_pos S.digits]
    exact mem_image_of_mem _ (mem_univ w)
  exact fun v w h => S.value_injective n (S.separated n (hw v) (hw w) h)

def projectedMoment (q : ℝ) (t : ℕ) (ξ : Measure ℤ_[S.p]) :=
  ∑ x : Level S.p t, (ξ.real (ball t x)) ^ q

theorem projected_eq (q : ℝ) (t : ℕ) :
    S.projectedMoment q t S.μ = S.moment q t := S.μ_moment _ _

theorem probability_submult (hq : 1 < q) (n k : ℕ) :
    S.projectedMoment q (S.e*(n+k)) S.μ ≤
      S.projectedMoment q (S.e*n) S.μ * S.projectedMoment q (S.e*k) S.μ ∧
    S.m (S.e*(n+k)) ≤ S.m (S.e*n) * S.m (S.e*k) := by
  simp only [projected_eq,moment_multiple,m_multiple,pow_add,
    Real.mul_rpow (by positivity : 0 ≤ (S.D.card:ℝ)^n) (by positivity : 0 ≤ (S.D.card:ℝ)^k),
    div_mul_div_comm]
  exact ⟨div_le_div_of_nonneg_right ((S.Q_sub hq).sub n k) (by positivity),
    div_le_div_of_nonneg_right (S.M_sub.sub n k) (by positivity)⟩

theorem moment_comparison (hq : 1 < q) (t : ℕ) :
    S.m t ^ q ≤ S.projectedMoment q t S.μ ∧
      S.projectedMoment q t S.μ ≤ S.m t ^ (q-1) := by
  rw [projected_eq,m_eq]
  exact ⟨S.moment_lower _,S.moment_upper hq _⟩

/-- Lemma 5.3(b) with the actual series law and every integer depth. -/
theorem probability_rates (hq : 1 < q) :
    Tendsto (fun t : ℕ => -logb S.p (S.projectedMoment q t S.μ) / t) atTop (𝓝 (S.τ hq)) ∧
    Tendsto (fun t : ℕ => -logb S.p (S.m t) / t) atTop (𝓝 S.σ) ∧
    S.σ ≤ S.τ hq / (q-1) ∧ S.τ hq / (q-1) ≤ q / (q-1) * S.σ ∧ S.σ ≤ S.star := by
  simp only [projected_eq,m_eq]
  exact ⟨S.moment_limit hq,S.max_limit,S.compare_moments hq⟩

theorem tail_zero (n : ℕ) :
    ∀ᵐ z ∂S.tailLaw n, PadicInt.toZModPow (S.e*n) z = 0 := by
  rw [tailLaw,ae_map_iff (by fun_prop) (ball_measurable _ 0)]
  refine Eventually.of_forall fun z => ?_
  have hb : (S.base : Level S.p (S.e*n))^n = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (S.tail_dvd le_rfl)
  rw [map_mul,map_pow,map_natCast,hb,zero_mul]

theorem prefix_restricted (n : ℕ) (x : Level S.p (S.e*n)) :
    S.μ.restrict (ball (S.e*n) x) =
      (S.prefixLaw n).restrict (ball (S.e*n) x) ∗ S.tailLaw n := by
  rw [S.prefix_tail n,Measure.conv,Measure.conv,Measure.restrict_map (by fun_prop)
    (ball_measurable _ _), Measure.restrict_prod_eq_prod_univ]
  apply congrArg (Measure.map _)
  apply Measure.restrict_congr_set
  have h : ∀ᵐ z ∂((S.prefixLaw n).prod (S.tailLaw n)),
      PadicInt.toZModPow (S.e*n) z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (S.tail_zero n)
  filter_upwards [h] with z hz
  change (PadicInt.toZModPow (S.e*n) (z.1+z.2) = x) =
    (PadicInt.toZModPow (S.e*n) z.1 = x ∧ z.2 ∈ Set.univ)
  simp only [map_add,hz,add_zero,Set.mem_univ,and_true]

/-- Conditioning on the first en residue digits changes only the prefix law. -/
theorem conditional_convolution (n : ℕ) (x : Level S.p (S.e*n)) :
    (S.μ (ball (S.e*n) x))⁻¹ • S.μ.restrict (ball (S.e*n) x) =
    ((S.μ (ball (S.e*n) x))⁻¹ • (S.prefixLaw n).restrict (ball (S.e*n) x)) ∗
      S.tailLaw n := by
  rw [S.prefix_restricted,Measure.conv_smul_left]

end
end EvenPowerDigits.Dim.System
