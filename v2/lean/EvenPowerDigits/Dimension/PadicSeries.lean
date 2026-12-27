import EvenPowerDigits.Dimension.Conditional
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.NumberTheory.Padics.ProperSpace

/-! The random series is an actual convergent series in the p-adic integers.
Its law is the pushforward of an infinite product of one-digit laws. -/

namespace EvenPowerDigits.Dim

noncomputable section

open Finset MeasureTheory
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

scoped instance padicMeasurable : MeasurableSpace ℤ_[p] := borel ℤ_[p]

scoped instance padicBorel : BorelSpace ℤ_[p] := ⟨rfl⟩

def ball (t : ℕ) (x : Level p t) : Set ℤ_[p] := {z | PadicInt.toZModPow t z = x}

theorem ball_center (t : ℕ) (z : ℤ_[p]) :
    ball t (PadicInt.toZModPow t z) = Metric.closedBall z ((p:ℝ)⁻¹^t) := by
  ext y
  rw [Metric.mem_closedBall,dist_eq_norm,inv_pow, ← zpow_natCast,← zpow_neg,
    PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
    sub_eq_zero]
  rfl

theorem ball_measurable (t : ℕ) (x : Level p t) : MeasurableSet (ball t x) := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have h : PadicInt.toZModPow t (x.val:ℤ_[p]) = x := by rw [map_natCast,ZMod.natCast_zmod_val]
  rw [← h,ball_center]
  exact Metric.isClosed_closedBall.measurableSet

namespace System

variable (S : System)

instance : Fact S.p.Prime := ⟨S.prime⟩

theorem base_small : ‖(S.base : ℤ_[S.p])‖ < 1 := by
  have h : ‖(S.p:ℤ_[S.p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ S.prime_gt
  rw [base,P,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
    (pow_lt_one₀ (norm_nonneg _) h S.exponent.ne')

def series (a : ℕ → S.D) : ℤ_[S.p] := ∑' i : ℕ, ((a i).val:ℤ_[S.p]) * (S.base:ℤ_[S.p])^i

theorem summable_digits (a : ℕ → S.D) :
    Summable (fun i : ℕ => ((a i).val:ℤ_[S.p]) * (S.base:ℤ_[S.p])^i) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) S.base_small) ?_
  intro i
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem measurable_series : Measurable S.series := by
  apply Measurable.tsum
  intro i
  exact ((measurable_of_countable (fun d : S.D => (d.val:ℤ_[S.p]))).comp
    (measurable_pi_apply i)).mul_const _

def first (n : ℕ) (a : ℕ → S.D) : Fin n → S.D := fun i => a i.val

theorem split_series (a : ℕ → S.D) (n : ℕ) :
    S.series a = ↑(value S.base (S.first n a)) +
      (S.base:ℤ_[S.p])^n * S.series (fun i => a (i+n)) := by
  unfold series
  rw [← (S.summable_digits a).sum_add_tsum_nat_add n,
    ← (S.summable_digits (fun i => a (i+n))).tsum_mul_left]
  congr 1
  · rw [value,← Fin.sum_univ_eq_sum_range _ n,Nat.cast_sum]
    simp only [first,Nat.cast_mul,Nat.cast_pow]
  apply tsum_congr
  intro i
  rw [pow_add]
  ring

theorem series_mod (t : ℕ) (a : ℕ → S.D) :
    PadicInt.toZModPow t (S.series a) = ↑(value S.base (S.first t a)) := by
  have hz : (↑(S.base^t) : Level S.p t) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (S.tail_dvd (S.depth_le t))
  rw [S.split_series a t,← Nat.cast_pow,map_add,map_natCast,map_mul,map_natCast,hz,
    zero_mul,add_zero]

def law (π : Measure S.D) [IsProbabilityMeasure π] : Measure ℤ_[S.p] :=
  (Measure.infinitePi (fun _ : ℕ => π)).map S.series

instance law_probability (π : Measure S.D) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (S.law π) :=
  Measure.isProbabilityMeasure_map S.measurable_series.aemeasurable

instance digits_nonempty : Nonempty S.D := by
  have h := S.many
  exact Finset.nonempty_coe_sort.mpr (card_pos.mp (by omega))

def uniform : Measure S.D := (PMF.uniformOfFintype S.D).toMeasure

instance uniform_probability : IsProbabilityMeasure S.uniform := by
  unfold uniform
  infer_instance

def μ := S.law S.uniform

instance : IsProbabilityMeasure S.μ := S.law_probability _

theorem uniform_singleton (d : S.D) : S.uniform.real {d} = (S.D.card:ℝ)⁻¹ := by
  rw [Measure.real_def,uniform,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp

end System
end
end EvenPowerDigits.Dim
