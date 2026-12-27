module

public import CountingV3.SliceRate

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-- The two estimates needed for the nonnegative majorant in Section 6.
The array U at fixed k,j can be taken from the absolute Fourier aliases.
It must satisfy both estimates with one constant independent of all lengths. -/
def Profiles (D : ℝ) :=
  ∀ k j : ℕ, 0 < k → k ≤ j → ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧
    ∀ w < k, ∀ s, s+w = k →
      N 4.15 (sigma s j w U) ≤ D*frontCost s w ∧
      ∀ r, j ≤ s+r → s+r ≤ j+1 → Prefix s r j k w U D

theorem factors (G : PairGrid.Classes) (data : LiftData)
    {D : ℝ} (hd : 1 ≤ D) (h : Profiles D) :
    ∃ M : ℝ, G.H ≤ M ∧ ∀ l k : ℕ, k ≤ l → k ≠ 0 → ThreeFactors l k M := by
  obtain ⟨E,he,hE⟩ := all_growth G data
  have hp : 0 ≤ loss D E := by unfold loss; positivity
  refine ⟨max G.H (loss D E*35),le_max_left ..,fun l k _ hk i j hij h₁ h₂ h₃ J B hb x => ?_⟩
  have ht : total i j k J B x =
      (mix k (fun (a : R5 i) (ξ : R5 j) => shared k J B x a ξ))^2 := (mix_sq ..).symm
  rw [ht]
  refine pow_le_pow_left₀ (mix_nn ..) ?_ 2
  obtain ⟨U,hu,hU⟩ := h k j (by omega) h₁
  simp_rw [slab_sum]
  refine (mix_sum ..).trans ?_
  have h₀ (w) (hw : w ∈ range k) :
      mix k (fun (a : R5 i) (ξ : R5 j) => slab k w J B x a ξ) ≤
        loss D E * errorScale l k * ratio^w := by
    have hw' := mem_range.mp hw
    let s := k-w
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by unfold s; omega : s ≤ i)
    obtain ⟨hl,hh⟩ := hU w hw' s (by unfold s; omega)
    exact (slab_mix (by unfold s; omega : 0 < s) hw' hb hu hd (hh r h₂ h₃) hl J x
      (hE s J x)).trans (slice_rate hij h₁ h₂ h₃ (by unfold s; omega) hd he)
  refine (sum_le_sum h₀).trans ?_
  rw [← mul_sum,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (weight_sum_le k) hp).trans
    (le_max_right ..)) (exp_pos _).le

end
end CountingV3.Projected
