import EvenPowerDigits.Dimension.PadicBalls
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Probability Haar measure on the compact additive group of 2-adic
integers. Inequalities on all residue balls imply measure domination. -/

namespace EvenPowerDigits.Questions

open Dim MeasureTheory TopologicalSpace Finset
open scoped ENNReal

noncomputable section

def full : PositiveCompacts ℤ_[2] :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar : Measure ℤ_[2] := Measure.addHaarMeasure full

instance : IsProbabilityMeasure haar := ⟨Measure.addHaarMeasure_self (K₀ := full)⟩
instance : haar.IsAddHaarMeasure := by unfold haar; infer_instance

theorem ball_same (t : ℕ) (x : Level 2 t) :
    haar (ball t x) = haar (ball t (0:Level 2 t)) := by
  have he : (fun y : ℤ_[2] => (x.val:ℤ_[2])+y) ⁻¹' ball t x =
      ball t (0:Level 2 t) := by
    ext y
    change PadicInt.toZModPow t ((x.val:ℤ_[2])+y) = x ↔ PadicInt.toZModPow t y = 0
    rw [map_add,map_natCast,ZMod.natCast_zmod_val,add_eq_left]
  rw [← he,measure_preimage_add]

theorem balls_disjoint (t : ℕ) (s : Finset (Level 2 t)) :
    (s : Set (Level 2 t)).PairwiseDisjoint (ball t) := by
  intro x _ y _ hxy
  exact Set.disjoint_left.mpr fun _ hx hy => hxy
    ((show PadicInt.toZModPow t _ = x from hx).symm.trans hy)

theorem haar_ball (t : ℕ) (x : Level 2 t) : haar.real (ball t x) = 1/(2:ℝ)^t := by
  have he : (⋃ y ∈ (univ : Finset (Level 2 t)), ball t y) = Set.univ := by
    ext z
    simp [ball]
  have h := measureReal_biUnion_finset (μ := haar) (balls_disjoint t univ)
    (fun y _ => ball_measurable _ y)
  have hc (y : Level 2 t) : haar.real (ball t y) = haar.real (ball t x) := by
    rw [Measure.real_def,Measure.real_def,ball_same t y,ball_same t x]
  rw [he,Measure.real_def,measure_univ,ENNReal.toReal_one] at h
  simp only [hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [eq_div_iff (by positivity),mul_comm]
  exact h.symm

def inside (U : Set ℤ_[2]) (t : ℕ) :=
  by classical exact (univ : Finset (Level 2 t)).filter fun x => ball t x ⊆ U

def approx (U : Set ℤ_[2]) (t : ℕ) := ⋃ x ∈ inside U t, ball t x

theorem mem_approx (U : Set ℤ_[2]) (t : ℕ) (z : ℤ_[2]) :
    z ∈ approx U t ↔ ball t (PadicInt.toZModPow t z) ⊆ U := by
  classical
  simp [approx,inside,show ∀ x : Level 2 t, z ∈ ball t x ↔ PadicInt.toZModPow t z = x
    from fun _ => Iff.rfl]

theorem approx_mono (U : Set ℤ_[2]) : Monotone (approx U) := by
  intro t u h z hz
  rw [mem_approx] at hz ⊢
  exact ((ball_subset h).mpr (reduce_padic h z)).trans hz

theorem approx_union (U : Set ℤ_[2]) (hU : IsOpen U) : ⋃ t, approx U t = U := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨t,ht⟩
    exact (mem_approx _ _ _).mp ht rfl
  intro hz
  obtain ⟨_,⟨t,x,rfl⟩,hx,hh⟩ := (balls_basis 2).exists_subset_of_mem_open hz hU
  refine ⟨t,(mem_approx _ _ _).mpr ?_⟩
  rw [show PadicInt.toZModPow t z = x from hx]
  exact hh

theorem le_of_balls {μ ν : Measure ℤ_[2]} [ν.OuterRegular]
    (h : ∀ t, ∀ x : Level 2 t, μ (ball t x) ≤ ν (ball t x)) :
    μ ≤ ν := by
  have hU (U : Set ℤ_[2]) (ho : IsOpen U) : μ U ≤ ν U := by
    rw [← approx_union U ho,(approx_mono U).measure_iUnion,(approx_mono U).measure_iUnion]
    refine iSup_mono fun t => ?_
    have he := balls_disjoint t (inside U t)
    rw [approx,measure_biUnion_finset he (fun x _ => ball_measurable _ x),
      measure_biUnion_finset he (fun x _ => ball_measurable _ x)]
    exact sum_le_sum fun x _ => h t x
  intro A
  rw [Set.measure_eq_iInf_isOpen A ν]
  exact le_iInf fun U => le_iInf fun hsub => le_iInf fun ho =>
    (measure_mono hsub).trans (hU U ho)

end
end EvenPowerDigits.Questions
