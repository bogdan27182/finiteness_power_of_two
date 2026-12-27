module

public import CountingV3.TwistBound

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {l k : ℕ}

theorem projection_identity (f : R5 (l+k) → ℝ) :
    av (fun a => (avg l k f a)^2) = av (fun θ => (P k f θ)^2) := by
  rw [← av_down (j := k)]
  simp_rw [avg_eq]

theorem projected_raw {M : ℝ} (T : Finset (R5 l)) (f : R5 (l+k) → ℝ)
    (h : av (fun θ => (P k f θ)^2) ≤ M^2) :
    Raw T 2 M (fun a => |avg l k f a|) := by
  rw [← projection_identity f,av,div_le_iff₀ (by positivity),mul_comm] at h
  simp only [Raw,Real.rpow_two,sq_abs]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun a _ _ => sq_nonneg _)).trans h

theorem inverse_unit (s : ℕ) (hs : 0 < s) {C : ℕ} (hc : ¬5 ∣ C) :
    ¬5 ∣ inverse s C :=
  val_unit hs (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ (unit_nat s hc)))

/-- The nonnegative three-factor estimate of Section 6. The frequency is
kept in the subgroup of multiples of 5^k, with counting measure. -/
def ThreeFactors (l k : ℕ) (M : ℝ) :=
  ∀ i j, l+k = i+j → k ≤ j → j ≤ i → i ≤ j+1 →
    ∀ J B, ¬5 ∣ B → ∀ x, total i j k J B x ≤ (M * errorScale l k)^2

theorem quadratic_of_factors {M : ℝ} (hl : 1 ≤ l) (T : Finset (R5 l))
    (h : ∀ k ≤ l, k ≠ 0 → ThreeFactors l k M) : Quadratic T M := by
  intro k hk hk' J C hc x
  apply projected_raw
  change av (fun θ => (P k (err (l+k) k J C x) θ)^2) ≤ _
  let j := (l+k)/2
  let i := l+k-j
  have he : l+k = i+j := by unfold i j; omega
  have hh := h k hk hk' i j he (by unfold j; omega) (by unfold i j; omega)
    (by unfold i j; omega) J (inverse (i+j) C) (inverse_unit _ (by omega) hc) (-x)
  have ht := (shared_bound (by unfold i j; omega : 0 < i)
    (by unfold i j; omega : j ≤ i) (by unfold j; omega : k ≤ j) J C x).trans hh
  rw [← he] at ht
  exact ht

end
end CountingV3.Projected
