module

public import CountingV3.SampleTests

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law
variable (A : Alphabet) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i)

theorem mass_aug (c : ℤ) :
    (full A u hu).massAt A.m c ≤ A.massAt A.m c + ∑ z, u z := by
  unfold Alphabet.massAt Alphabet.words
  simp only [sum_filter]
  refine (sum_full A u hu (fun v x => if (2:ℤ)^A.m ∣ v-c then x else 0)).le.trans ?_
  exact add_le_add le_rfl (sum_le_sum fun ξ _ => by split; exact le_rfl; exact hu _)

theorem V_aug (c : ℤ) (x : ℝ) (a : R5 A.m) :
    (full A u hu).V A.m c x a 0 ≤ A.V A.m c x a 0 + (∑ z, u z) * 3^A.m := by
  unfold Alphabet.V Alphabet.words
  simp only [sum_filter]
  refine (sum_full A u hu (fun v w => if (2:ℤ)^A.m ∣ v-c then
    w * phi A.m x (a*v+0) else 0)).le.trans ?_
  rw [sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun ξ _ => ?_)
  split
  · exact mul_le_mul_of_nonneg_left (lift_max ..) (hu _)
  exact mul_nonneg (hu _) (by positivity)

theorem poly_aug (x : ℝ) :
    ‖(full A u hu).polyW A.m x‖ ≤ ‖A.polyW A.m x‖ + ∑ z, u z := by
  have he := sum_full A u hu (fun v w => (w:ℂ)*e ((v:ℝ)*x))
  unfold Alphabet.polyW Alphabet.poly
  rw [he]
  refine (norm_add_le ..).trans (add_le_add le_rfl ((norm_sum_le ..).trans ?_))
  refine sum_le_sum fun z _ => ?_
  rw [_root_.norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu z)]

theorem psi_aug (x : ℝ) (a : R5 A.m) :
    (full A u hu).psi A.m x a ≤ A.psi A.m x a + ∑ z, u z := by
  unfold Alphabet.psi Alphabet.lift
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun v _ => poly_aug A u hu _)) (by positivity)).trans ?_
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity)]

theorem psi_norm (x : ℝ) :
    Slope.N 3 ((full A u hu).psi A.m x) ≤ Slope.N 3 (A.psi A.m x) + ∑ z, u z := by
  have nn := sum_nonneg (s := univ) (fun z _ => hu z)
  refine (N_mono (by norm_num) ((full A u hu).psi_nn _ _) (psi_aug A u hu x)).trans ?_
  exact (N_add (by norm_num) (A.psi_nn A.m x) (fun _ => nn)).trans (by
    rw [N_const (by norm_num) _ nn])

end
end CountingV3.Projected.Sample
