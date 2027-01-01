module

public import CountingV3.PaperEstimates

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

namespace Series

/-- Decompose the infinite affine sum by the joint decimal residue.
The quinary residue of the frequency minus c determines its phase. -/
theorem regroup (F : Series) (m : ℕ) (c : ℤ) (x : ℝ) (a : R5 m) :
    F.value m c x a = ∑ z, F.total m c z * phi m x (a*(z+c)) := by
  let w (z : R5 m) (i : ℕ) := if target m (F.freq i-c) z then F.wt i else 0
  have hw (z : R5 m) : Summable (w z) := by
    refine Summable.of_nonneg_of_le ?_ ?_ F.summable
    · intro i; unfold w; split; exact F.nonneg _; exact le_rfl
    · intro i; unfold w; split; exact le_rfl; exact F.nonneg _
  let f (z : R5 m) (i : ℕ) := w z i * phi m x (a*(z+c))
  have hs (z) (_ : z ∈ univ) : Summable (f z) := (hw z).mul_right _
  calc
    _ = ∑' i, ∑ z, f z i := by
      refine tsum_congr fun i => ?_
      by_cases hi : (2:ℤ)^m ∣ F.freq i-c
      · simp [f,w,target,hi,ite_mul]
      simp [f,w,target,hi]
    _ = _ := by
      rw [Summable.tsum_finsetSum hs]
      exact sum_congr rfl fun z _ => (hw z).tsum_mul_right _

/-- Hölder in the 5-adic coordinate, in cubed form to avoid root rounding. -/
theorem alias_bound (F : Series) {m : ℕ} (c : ℤ) (x : ℝ) (a : R5 m) (ha : ¬ 5 ∣ a.val) :
    F.value m c x a ^ 3 ≤ (∑ z, F.total m c z ^ (1.5:ℝ))^2 *
      ∑ z, (phi m x z)^3 := by
  have hu : IsUnit a := by simpa using unit_nat m ha
  let g (z : R5 m) := phi m x (a*(z+c))
  have he : ∑ z, g z ^ 3 = ∑ z, phi m x z ^ 3 :=
    Equiv.sum_comp ((Equiv.addRight (c:R5 m)).trans (Units.mulLeft hu.unit))
      (fun z => phi m x z ^ 3)
  have hg (z) : 0 ≤ g z := pos ..
  have hp : Real.HolderConjugate 1.5 3 := Real.holderConjugate_iff.mpr (by norm_num)
  have hb := Real.inner_le_Lp_mul_Lq_of_nonneg univ hp
    (fun z _ => F.total_nn m c z) (fun z _ => hg z)
  have hn : 0 ≤ ∑ z, F.total m c z * g z := sum_nonneg fun _ _ => mul_nonneg (F.total_nn ..) (hg _)
  rw [regroup]
  refine (pow_le_pow_left₀ hn hb 3).trans ?_
  have h₁ : 0 ≤ ∑ z, F.total m c z ^ (1.5:ℝ) :=
    sum_nonneg fun z _ => rpow_nonneg (F.total_nn ..) _
  have h₂ : 0 ≤ ∑ z, g z ^ (3:ℝ) := sum_nonneg fun z _ => rpow_nonneg (hg z) _
  rw [mul_pow,← Real.rpow_mul_natCast h₁,← Real.rpow_mul_natCast h₂,
    show (1/1.5:ℝ)*↑(3:ℕ) = 2 by norm_num,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,
    Real.rpow_two,Real.rpow_one,← he]
  simp only [Real.rpow_ofNat,le_refl]

end Series

end
end CountingV3.Projected
