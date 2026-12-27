module

public import CountingV3.SampleWindow

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {N K T : ℕ} [NeZero N] {L E : ℝ}

theorem cauchy {α : Type} [Fintype α] {p q : α → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∑ i, p i^2 ≤ a^2) (hq : ∑ i, q i^2 ≤ b^2) :
    ∑ i, p i*q i ≤ a*b :=
  (Real.sum_mul_le_sqrt_mul_sqrt univ p q).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha,hp⟩) (Real.sqrt_le_iff.mpr ⟨hb,hq⟩)
       (by positivity) ha)

theorem bound_l1 (hk : 0 < K) (ht : 0 < T) (hn : N = K*T^2)
    (hl : 0 ≤ L) (he : 0 ≤ E) {f : ZMod N → ℂ}
    (hf : ∀ a, ‖f a‖ ≤ E) (hd : ∀ a, ‖diff f a‖ ≤ L/N) :
    ∑ ξ, ‖dft f ξ‖ ≤ T*E + L/T := by
  have hh : K ≤ N := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have heq : (N:ℝ) = K*(T:ℝ)^2 := by exact_mod_cast hn
  have h₀ (p : ℕ → ℂ) (B : ℝ) (hp : ∀ i < K, ‖p i‖ ≤ B) :
      ∑ ξ : ZMod N, ‖kernelSum K p ξ‖^2 ≤ (K*(T:ℝ)*B)^2 :=
    (window hh p hp).trans (by rw [heq]; exact le_of_eq (by ring))
  have hr (i : ℕ) (hi : i < K) : ‖ramp K i‖ ≤ (K:ℝ) := by
    have hh : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
    rw [ramp,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  rw [mul_sum]
  have hx (ξ) : (K:ℝ)*‖dft f ξ‖ ≤ ‖kernelSum K (fun _ => 1) ξ‖*‖dft f ξ‖ +
      ‖kernelSum K (ramp K) ξ‖*‖dft (diff f) ξ‖ := by
    rw [← Complex.norm_natCast,← norm_mul,smooth,← norm_mul,← norm_mul]
    exact norm_add_le ..
  refine (sum_le_sum (fun ξ _ => hx ξ)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (cauchy (by positivity) he (h₀ _ 1 (by simp)) (dft_bound hf))
    (cauchy (by positivity) (div_nonneg hl (by positivity)) (h₀ _ _ hr) (dft_bound hd))).trans ?_
  rw [heq]
  exact le_of_eq (by field_simp)

theorem sum_l1 (ht : 0 < T) (hn : T^2 ≤ N) (hl : 0 ≤ L) {u : ZMod N → ℝ}
    (hu : ∑ a, u a^2 ≤ (L/N)^2) : ∑ a, u a ≤ L/T := by
  have := npos (N := N)
  have hh : ∑ _ : ZMod N, (1:ℝ)^2 ≤ (N/(T:ℝ))^2 := by
    simp only [one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,div_pow,
      le_div_iff₀ (by positivity : 0 < (T:ℝ)^2),sq (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
  simpa only [one_mul] using
    (cauchy (by positivity) (div_nonneg hl (by positivity)) hh hu).trans
      (show (N/(T:ℝ))*(L/N) ≤ L/T by exact le_of_eq (by field_simp))

end
end CountingV3.Projected.Sample
