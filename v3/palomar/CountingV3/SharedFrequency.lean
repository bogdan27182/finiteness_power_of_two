module

public import CountingV3.QuadraticPhase

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j : ℕ}

def productTerm (a : R5 i) (ξ : R5 j) (β : ℤ) (x : ℝ) (p : ℕ) :=
  phi i x (a*p) * factor a.val p (phaseD i j β p) ξ

theorem prefix_bound (h : j ≤ i) (a : R5 i) (ξ : R5 j) (p : ℕ)
    (hp : ¬ 5 ∣ p) (c β : ℤ) (x : ℝ) :
    ‖fourier (fun u : R5 j => ∑ v ∈ fiber j c, term (i+j) β x (p+10^i*v) (join a u)) ξ‖ ≤
      productTerm a ξ β x p := by
  let z := x+↑(a.val*p)
  let d := phaseD i j β p
  let f (n : ℕ) (u : R5 j) := ∑ v ∈ fiber j c, wave a.val p d v (branch i j n z) u
  let e := char5 ((a.val:R5 (i+j)) * (p:R5 (i+j))^2 * (β:R5 (i+j)))
  have he (u : R5 j) : (∑ v ∈ fiber j c, term (i+j) β x (p+10^i*v) (join a u)) =
      e * ∑ n ∈ range (2^i), (weight i j n z:ℂ)*f n u := by
    simp_rw [term_split h,← mul_sum]
    rw [sum_comm]
    unfold f
    simp_rw [← mul_sum]
    rfl
  simp_rw [he]
  rw [fourier_mul,norm_mul,show ‖e‖ = 1 from char_norm _,one_mul,fourier_sum,
    productTerm,show a*(p:R5 i) = ↑(a.val*p) by simp,phi_cast,← weight_sum i j,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [fourier_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (wave_bound _ _ _ _ (unit_nat j hp) _ _) (weight_nonneg ..)

theorem lower_complex (hi : 0 < i) (j J : ℕ) :
    ∃ U : ℕ → ℤ, ∀ g : ℕ → ℂ,
      ∑ W ∈ lowerWords (i+j) J, g W =
        ∑ p ∈ lowerWords i J, ∑ v ∈ fiber j (U p), g (p+10^i*v) := by
  obtain ⟨U,h⟩ := lower_split hi j J
  refine ⟨U,fun g => ?_⟩
  apply Complex.ext
  · simp only [Complex.re_sum]; exact h (fun v => (g v).re)
  simp only [Complex.im_sum]; exact h (fun v => (g v).im)

def mode (s J : ℕ) (β : ℤ) (x : ℝ) (θ : R5 s) :=
  ∑ W ∈ lowerWords s J, term s β x W θ

theorem mode_bound (hi : 0 < i) (h : j ≤ i) (J : ℕ) (a : R5 i) (ξ : R5 j)
    (β : ℤ) (x : ℝ) :
    ‖fourier (fun u : R5 j => mode (i+j) J β x (join a u)) ξ‖ ≤
      ∑ p ∈ lowerWords i J, productTerm a ξ β x p := by
  obtain ⟨U,hU⟩ := lower_complex hi j J
  simp only [mode,hU]
  rw [fourier_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun p hp =>
    prefix_bound h a ξ p (mem_filter.mp hp).2 (U p) β x)

end
end CountingV3.Projected
