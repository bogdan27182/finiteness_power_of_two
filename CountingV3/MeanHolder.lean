module

public import CountingV3.Noise

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Interpolation between a uniform bound and the second moment,
followed by Hölder in the lower slope. -/
variable {s : ℕ} {p q r : ℝ} {f g : R5 s → ℝ}

theorem holder (hp : Real.HolderConjugate p q) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    av (fun i => f i*g i) ≤ N p f * N q g := by
  have he := hp.inv_add_inv_eq_one
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hp (fun i _ => hf i) (fun i _ => hg i)
  unfold N av
  rw [Real.div_rpow (sum_nonneg fun i _ => rpow_nonneg (hf i) _) (by positivity),
    Real.div_rpow (sum_nonneg fun i _ => rpow_nonneg (hg i) _) (by positivity),
    div_mul_div_comm, ← Real.rpow_add (by positivity),one_div,one_div,he,Real.rpow_one]
  simpa only [one_div] using div_le_div_of_nonneg_right h (by positivity : 0 ≤ (5:ℝ)^s)

theorem interpolate {M V : ℝ} (hp : 2 ≤ p) (hf : ∀ a, 0 ≤ f a) (hm : 0 ≤ M)
    (ht : ∀ a, f a ≤ M) (hv : av (fun a => (f a)^2) ≤ V) :
    av (fun a => (f a)^p) ≤ M^(p-2)*V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (rpow_nonneg hm (p-2)))
  rw [← av_mul]
  refine av_mono fun a => ?_
  have h₀ (x : ℝ) (hx : 0 ≤ x) : x^p = x^(p-2)*x^2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) (by norm_num),
      sub_add_cancel]
  rw [h₀ _ (hf a)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hf a) (ht a) (by linarith)) (sq_nonneg _)

theorem mixed {M : ℝ} (hp : 2 ≤ p) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hm : 0 ≤ M) (ht : ∀ a, f a ≤ M) :
    av (fun i => f i ^ p * g i) ≤ M^(2*p/3.5) * (N p f ^ (p*(3/7:ℝ)) * N 1.75 g) := by
  have hp' : 0 < p := by linarith
  let a := p*(3/7:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h₀ : Real.HolderConjugate (7/3) 1.75 := Real.holderConjugate_iff.mpr (by norm_num)
  have he : N (7/3) (fun i => f i ^ a) = (N p f)^a := by
    unfold N
    rw [← Real.rpow_mul (av_nonneg fun i => rpow_nonneg (hf i) _),
      show (1/p)*a = 1/(7/3) by unfold a; field_simp]
    have hh (i) : (f i^a)^(7/3:ℝ) = f i ^ p := by
      rw [← Real.rpow_mul (hf i),show a*(7/3)=p by unfold a; ring]
    simp_rw [hh]
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (holder h₀ (f := fun i => f i^a) (fun i => rpow_nonneg (hf i) _) hg) (by positivity))
  rw [← av_mul]
  refine av_mono fun i => ?_
  have hx : f i^p = f i^(2*p/3.5)*f i^a := by
    rw [← Real.rpow_add_of_nonneg (hf i) (by positivity) ha.le,
      show 2*p/3.5+a=p by unfold a; ring]
  rw [← mul_assoc,hx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (hf i) (ht i) (by positivity)) (rpow_nonneg (hf i) _)) (hg i)

end
end CountingV3.Slope
