import EvenPowerDigits.Dimension.PadicBalls
import Mathlib.MeasureTheory.Group.Convolution

/-! The prefix/tail convolution as an equality of Borel measures. -/

namespace EvenPowerDigits.Dim.System

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

variable (S : System)

/-- Uniform measure on the integers represented by the n-digit words. -/
def prefixLaw (n : ℕ) : Measure ℤ_[S.p] :=
  ((S.D.card:ℝ≥0∞)^n)⁻¹ • ∑ w ∈ S.words n, Measure.dirac (w:ℤ_[S.p])

instance prefix_probability (n : ℕ) : IsProbabilityMeasure (S.prefixLaw n) := by
  constructor
  have hd : (S.D.card:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show S.D.card ≠ 0 by have := S.many; omega)
  rw [prefixLaw,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  simp only [measure_univ,sum_const,nsmul_eq_mul,words_card,Nat.cast_pow,mul_one]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ hd) (by finiteness)

theorem prefix_ball (n t : ℕ) (x : Level S.p t) :
    (S.prefixLaw n).real (ball t x) = S.prefixMass n t x := by
  rw [Measure.real_def,prefixLaw,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun w _ => measure_ne_top _ _),inv_mul_eq_div,prefixMass,hits]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [Measure.dirac_apply' _ (ball_measurable _ _),Set.indicator]
  have he : (w:ℤ_[S.p]) ∈ ball t x ↔ (w:Level S.p t) = x := by
    change PadicInt.toZModPow t (w:ℤ_[S.p]) = x ↔ _
    rw [map_natCast]
  simp [he,apply_ite ENNReal.toReal]

theorem prefix_agrees (n : ℕ) (x : Level S.p (S.e*n)) :
    (S.prefixLaw n) (ball (S.e*n) x) = S.μ (ball (S.e*n) x) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← Measure.real_def,← Measure.real_def,prefix_ball,μ_ball,S.prefix_eq le_rfl]

def tailLaw (n : ℕ) := S.μ.map (fun x => (S.base:ℤ_[S.p])^n*x)

instance tail_probability (n : ℕ) : IsProbabilityMeasure (S.tailLaw n) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem sum_dirac_conv (U : Finset ℕ) (n : ℕ) :
    (∑ w ∈ U, Measure.dirac (w:ℤ_[S.p])) ∗ S.tailLaw n =
      ∑ w ∈ U, S.μ.map (fun x => (w:ℤ_[S.p]) + (S.base:ℤ_[S.p])^n*x) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w U hw ih =>
    rw [sum_insert hw,sum_insert hw,Measure.add_conv,ih,Measure.dirac_conv]
    congr 1
    unfold tailLaw
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

theorem affine_ball (n w t : ℕ) (x : Level S.p t) :
    (S.μ.map (fun y => (w:ℤ_[S.p]) + (S.base:ℤ_[S.p])^n*y)).real (ball t x) =
      ∑ y : Level S.p t, if (w:Level S.p t) + S.base^n*y = x then S.mass t y else 0 := by
  let U := univ.filter (fun y : Level S.p t => (w:Level S.p t) + S.base^n*y = x)
  have he : (fun y => (w:ℤ_[S.p]) + (S.base:ℤ_[S.p])^n*y) ⁻¹' ball t x =
      ⋃ y ∈ U, ball t y := by
    ext z
    simp [U,ball, @eq_comm _ (PadicInt.toZModPow t z)]
  have hd : (U : Set (Level S.p t)).PairwiseDisjoint (ball t) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun z ha hb =>
      hab ((show PadicInt.toZModPow t z = a from ha).symm.trans hb)
  rw [Measure.real_def,Measure.map_apply (by fun_prop) (ball_measurable _ _),he,
    ← Measure.real_def,measureReal_biUnion_finset hd (fun y _ => ball_measurable t y),
    ← sum_filter]
  exact sum_congr rfl fun y _ => S.μ_ball t y

/-- Lemma 5.3(a). -/
theorem prefix_tail (n : ℕ) : S.μ = S.prefixLaw n ∗ S.tailLaw n := by
  apply measure_ext_balls
  intro t x
  rw [μ_ball,S.mass_convolution n t,Measure.real_def,prefixLaw,Measure.conv_smul_left,
    sum_dirac_conv,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun w _ => measure_ne_top _ _),inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun w _ => (S.affine_ball n w t x).symm

def unitLaw (a : ℤ_[S.p]ˣ) := S.μ.map (fun z => (a:ℤ_[S.p])*z)

def unitResidue (t : ℕ) (a : ℤ_[S.p]ˣ) : (Level S.p t)ˣ :=
  Units.map (PadicInt.toZModPow t).toMonoidHom a

theorem unit_ball (a : ℤ_[S.p]ˣ) (t : ℕ) (x : Level S.p t) :
    (S.unitLaw a).real (ball t x) = S.mass t (↑(S.unitResidue t a)⁻¹*x) := by
  have he : (fun z => (a:ℤ_[S.p])*z) ⁻¹' ball t x =
      ball t ((↑(S.unitResidue t a)⁻¹:Level S.p t)*x) := by
    ext z
    change PadicInt.toZModPow t ((a:ℤ_[S.p])*z) = x ↔ PadicInt.toZModPow t z = _
    rw [map_mul,Units.eq_inv_mul_iff_mul_eq]
    rfl
  rw [unitLaw,Measure.real_def,Measure.map_apply (by fun_prop) (ball_measurable _ _),he,
    ← Measure.real_def,μ_ball]

/-- Lemma 5.3(c) for the pushforward by a p-adic unit. -/
theorem conditional_ball (a : ℤ_[S.p]ˣ) {t u : ℕ} (ht : t < u)
    {x : Level S.p u} {y : Level S.p t} (h : ball u x ⊆ ball t y)
    (hy : 0 < (S.unitLaw a).real (ball t y)) :
    (S.unitLaw a).real (ball u x) / (S.unitLaw a).real (ball t y) ≤
      S.m (u - S.e * (t ⌈/⌉ S.e)) := by
  rw [S.unit_ball] at hy
  rw [S.unit_ball,S.unit_ball,S.m_eq]
  exact S.unit_bound ht.le (S.unitResidue u a) (S.unitResidue t a)
    (reduce_padic ht.le (a:ℤ_[S.p])) x y ((ball_subset ht.le).mp h) hy

end
end EvenPowerDigits.Dim.System
