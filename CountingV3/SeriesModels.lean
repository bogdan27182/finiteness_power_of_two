module

public import CountingV3.SeriesBounds

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

namespace Series
variable {m r N : ℕ} [NeZero N] {F : Series}

def budget (F : Series) := max 1 ((∑' i, F.wt i) + 1)

theorem one_model (h : F.Digit) (N : ℕ) [NeZero N] :
    ∃ P : Law, P.Model 1 N ∧ (∀ c z, P.total 1 c z ≤ 1.81) ∧ P.norm ≤ F.budget := by
  have hn := npos (N := N)
  obtain ⟨k,hk,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (F.tail_small (by positivity : 0 < (0.01:ℝ)/N))).exists
  obtain ⟨u,hu,hu',hv⟩ := F.finite_model (by decide : 8 ≤ 8) hk h.1 ht.le
  let A := F.trunc (by decide : 8 ≤ 8) hk
  refine ⟨_,hv,fun c z => ?_,?_⟩
  · refine (total_full A u hu 1 c z).trans ((add_le_add
      ((F.trunc_total (by decide : 8 ≤ 8) hk 1 c z).trans (h.2 c z)) hu').trans ?_)
    norm_num
  refine (norm_full A u hu).le.trans ((add_le_add (F.trunc_norm (by decide : 8 ≤ 8) hk)
    (hu'.trans (by norm_num : (0.01:ℝ) ≤ 1))).trans (le_max_right ..))

/-- The three estimates for one sufficiently long block of the
five-place weights. All sums use the original infinite series. -/
def Five (F : Series) (m : ℕ) :=
  F.Fits m ∧ ∃ H d T : ℝ, H < 2.9809^m ∧ d < 1.826952^m ∧ T < Alphabet.fiveRate^m ∧
    (∀ c, F.mass m c ≤ H) ∧ (∀ x, Slope.N 3 (F.psi m x) ≤ d) ∧
    (∀ a : R5 m, ¬ 5 ∣ a.val → ∀ c x, F.value m c x a ≤ T)

theorem five_model (hm : 8 ≤ m) (h : F.Five m) (N : ℕ) [NeZero N] :
    ∃ A : Alphabet, A.m = m ∧ (ofAlphabet A A.m).Model A.m N ∧
      ∀ c, (offset A c).LowCore := by
  obtain ⟨hf,H,d,T,hH,hd,hT,hmass,hpsi,hV⟩ := h
  let ε := min ((2.9809:ℝ)^m-H) (min ((1.826952^m-d)/3) ((Alphabet.fiveRate^m-T)/(2*3^m)))
  have he : 0 < ε := lt_min (sub_pos.mpr hH) (lt_min (div_pos (sub_pos.mpr hd) (by norm_num))
    (div_pos (sub_pos.mpr hT) (by positivity)))
  have he₁ : H + ε ≤ 2.9809^m := by
    have hh : ε ≤ 2.9809^m-H := min_le_left ..; linarith
  have he₂ : d + ε + ε < 1.826952^m := by
    have hh : ε ≤ (1.826952^m-d)/3 := (min_le_right ..).trans (min_le_left ..); linarith
  have he₃ : T + ε*3^m < Alphabet.fiveRate^m := by
    have hh : ε ≤ (Alphabet.fiveRate^m-T)/(2*3^m) := (min_le_right ..).trans (min_le_right ..)
    rw [le_div_iff₀ (by positivity)] at hh
    linarith only [hh,hT]
  have hn := npos (N := N)
  obtain ⟨k,hk,ht,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((F.tail_small (div_pos he hn)).and (F.tail_small he))).exists
  obtain ⟨u,hu,hu',hv⟩ := F.finite_model hm hk hf ht.le
  let A := F.trunc hm hk
  let C := full A u hu
  refine ⟨C,rfl,hv,fun t => ⟨by norm_num,by norm_num,?_,?_,?_⟩⟩
  · intro c
    change (offset C t).massAt C.m c.val ≤ (2.9809:ℝ)^m
    rw [offset_mass C t]
    exact (mass_aug A u hu _).trans ((add_le_add ((F.trunc_mass hm hk _).trans
      (hmass _)) hu').trans he₁)
  · refine mesh_exists he₂ ?_ _
    intro x
    change Slope.N 3 ((offset C t).psi C.m x) ≤ _
    rw [offset_psi C t]
    exact (psi_norm A u hu x).trans (add_le_add ((F.trunc_psi hm hk x).trans
      (add_le_add (hpsi x) hk'.le)) hu')
  intro a ha c
  refine mesh_exists he₃ ?_ _
  intro x
  refine (offset_V C t c.val x a).le.trans ?_
  exact (V_aug A u hu _ _ a).trans (add_le_add ((F.trunc_value hm hk _ _ a).trans
    (hV a ha.1 _ _)) (mul_le_mul_of_nonneg_right hu' (by positivity)))

end Series

end
end CountingV3.Projected
