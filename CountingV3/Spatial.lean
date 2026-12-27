module

public import CountingV3.Angular

@[expose] public section


/-! Spatial interpolation. Centering the digit polynomial preserves its
modulus. Interpolate the product with the comparison function, so the
error is quadratic in the mesh. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1500000

def centered (w : ℕ → ℂ) (x : ℝ) :=
  ∑ j ∈ range 10, w j * e (((j:ℝ)-4)*x)
def variation (w : ℕ → ℂ) := ∑ d ∈ range 10, ‖w d‖ * |(d:ℝ)-4|
def curvature (w : ℕ → ℂ) := ∑ d ∈ range 10, ‖w d‖ * ((d:ℝ)-4)^2

theorem norm_centered (w : ℕ → ℂ) (x : ℝ) : ‖centered w x‖ = ‖symbol w x‖ := by
  have he : centered w x = symbol w x * e (-4*x) := by
    rw [centered,symbol,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc,← e_add,show ((j:ℝ)-4)*x = x*j+ -4*x by ring]
  rw [he,norm_mul,norm_e,mul_one]

theorem symbol_lip (w : ℕ → ℂ) (a b : ℝ) :
    |‖symbol w a‖-‖symbol w b‖| ≤ variation w * (6.4*|a-b|) := by
  rw [← norm_centered,← norm_centered]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [centered,centered,← sum_sub_distrib,variation,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left (e_lip _ _ _) (norm_nonneg _)).trans (le_of_eq (by ring))

def mix (t a b : ℝ) := (1-t)*a+t*b

theorem symbol_chord (w : ℕ → ℂ) (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖symbol w (mix t a b)‖ ≤ mix t ‖symbol w a‖ ‖symbol w b‖ + curvature w * (5*(b-a)^2) := by
  simp only [← norm_centered]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add (norm_blend ht _ _) ?_)
  rw [norm_sub_rev]
  exact chord_sum _ w (fun d => (d:ℝ)-4) a b ht

theorem mixed_error {t A B u v L D : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : |A-B| ≤ L) (hd : |u-v| ≤ D) :
    mix t A B * mix t u v ≤ mix t (A*u) (B*v) + L*D/4 := by
  have hp := mul_le_mul h hd (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul] at hp
  have h₀ : 0 ≤ L*D := (abs_nonneg _).trans hp
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hp).1
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  unfold mix
  linarith only [h₁,mul_nonneg (sq_nonneg (t-1/2)) h₀]

def slack (w : ℕ → ℂ) (a b u v : ℝ) :=
  curvature w * (5*(b-a)^2) * max u v + variation w * (6.4*|a-b|) * |u-v|/4

theorem symbol_product (w : ℕ → ℂ) (a b : ℝ) {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖symbol w (mix t a b)‖ * mix t u v ≤
      mix t (‖symbol w a‖ * u) (‖symbol w b‖ * v) + slack w a b u v := by
  have ht' := sub_nonneg.mpr ht.2
  have hm : 0 ≤ mix t u v := add_nonneg (mul_nonneg ht' hu) (mul_nonneg ht.1 hv)
  have he : mix t u v ≤ max u v := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (le_max_left u v) ht',
      mul_le_mul_of_nonneg_left (le_max_right u v) ht.1]
  have h := mul_le_mul_of_nonneg_right (symbol_chord w a b ht) hm
  have hg := mixed_error ht (symbol_lip w a b) (le_refl |u-v|)
  have hh : 0 ≤ curvature w * (5*(b-a)^2) := by unfold curvature; positivity
  unfold slack
  linarith only [h,hg,mul_le_mul_of_nonneg_left he hh]

end
end CountingV3.Disc
