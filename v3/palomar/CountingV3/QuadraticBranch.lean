module

public import CountingV3.ProjectedModes

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s : ℕ}

def fourier (f : R5 s → ℂ) (ξ : R5 s) :=
  (∑ u, f u * char5 (u*ξ)) / (5:ℂ)^s

theorem fourier_sum {α : Type} (t : Finset α) (F : α → R5 s → ℂ) (ξ : R5 s) :
    fourier (fun u => ∑ w ∈ t, F w u) ξ = ∑ w ∈ t, fourier (F w) ξ := by
  simp only [fourier,sum_mul,← sum_div]
  rw [sum_comm]

theorem fourier_mul (c : ℂ) (f : R5 s → ℂ) (ξ : R5 s) :
    fourier (fun u => c*f u) ξ = c*fourier f ξ := by
  simp only [fourier,mul_assoc,← mul_sum,mul_div_assoc]

def supFT (s : ℕ) (b : R5 s) := ⨆ x : ℝ, ‖ft (phi s x) b‖

theorem ft_le (x : ℝ) (b : R5 s) : ‖ft (phi s x) b‖ ≤ supFT s b := by
  apply le_ciSup _ x
  refine ⟨3^s,?_⟩
  rintro _ ⟨y,rfl⟩
  change ‖ft (phi s y) b‖ ≤ (3:ℝ)^s
  rw [ft,norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (3^s:ℝ) ?_).trans ?_)
  · intro a _
    rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos ..)]
    exact lift_max ..
  simp [ZMod.card,mul_comm]

def wave (a p d v : R5 s) (x : ℝ) (u : R5 s) : ℂ :=
  char5 (d*(p*u+2*a*v)) * phi s x (a*v+u*p)

theorem wave_ft (a p d v : R5 s) (hp : IsUnit p) (x : ℝ) (ξ : R5 s) :
    fourier (wave a p d v x) ξ = ft (phi s x) (d+ξ*p⁻¹) * char5 (a*v*(d-ξ*p⁻¹)) := by
  let e := (Units.mulRight hp.unit).trans (Equiv.addLeft (a*v))
  rw [fourier,ft,div_mul_eq_mul_div,sum_mul]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun u _ => ?_
  change char5 _ * (phi s x (a*v+u*p):ℂ) * _ =
    (phi s x (a*v+u*p):ℂ) * char5 ((a*v+u*p)*(d+ξ*p⁻¹)) * _
  rw [mul_comm (char5 _) (↑(Slope.phi ..)),mul_assoc,mul_assoc _ (char5 _) (char5 _),← char_add,← char_add]
  congr 2
  linear_combination -u*ξ*(ZMod.mul_inv_of_unit p hp)

def factor (a p d ξ : R5 s) :=
  supFT s (d+ξ*p⁻¹) * phi s 0 (2^s*(d-ξ*p⁻¹)*a)

theorem wave_bound (a p d ξ : R5 s) (hp : IsUnit p) (x : ℝ) (c : ℤ) :
    ‖fourier (fun u => ∑ v ∈ fiber s c, wave a p d v x u) ξ‖ ≤ factor a p d ξ := by
  rw [fourier_sum]
  simp_rw [wave_ft _ _ _ _ hp]
  rw [← mul_sum,norm_mul]
  refine mul_le_mul (ft_le ..) ?_ (norm_nonneg _) ((norm_nonneg _).trans (ft_le x _))
  have he (v : ℕ) : char5 (a*(v:R5 s)*(d-ξ*p⁻¹)) =
      conj (char5 (-(a*(v:R5 s)*(d-ξ*p⁻¹)))) := by rw [char_conj,neg_neg]
  simp_rw [he]
  rw [← map_sum,Complex.norm_conj]
  exact filter_H ..

end
end CountingV3.Projected
