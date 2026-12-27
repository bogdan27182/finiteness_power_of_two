module

public import CountingV3.LowProduct

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j k s : ℕ}

def kept (j k : ℕ) := univ.filter (fun ξ : R5 j => 5^k ∣ ξ.val)
def mix (k : ℕ) (f : R5 i → R5 j → ℝ) :=
  √(av (fun a => ∑ ξ ∈ kept j k, (f a ξ)^2))

theorem mix_nn (k : ℕ) (f : R5 i → R5 j → ℝ) : 0 ≤ mix k f := sqrt_nonneg _

theorem mix_sq (k : ℕ) (f : R5 i → R5 j → ℝ) :
    mix k f ^ 2 = av (fun a => ∑ ξ ∈ kept j k, (f a ξ)^2) :=
  Real.sq_sqrt (av_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem mix_add (k : ℕ) (f g : R5 i → R5 j → ℝ) :
    mix k (fun a b => f a b + g a b) ≤ mix k f + mix k g := by
  let t := (univ : Finset (R5 i)) ×ˢ kept j k
  have he (f : R5 i → R5 j → ℝ) :
      mix k f = √(∑ u ∈ t, (f u.1 u.2)^2) / √((5:ℝ)^i) := by
    rw [mix,av,Real.sqrt_div (by positivity),sum_product]
  rw [he,he f,he g,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt t (fun u => f u.1 u.2) (fun u => g u.1 u.2)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp_rw [show ∀ x y : ℝ, (x+y)^2 = x^2+y^2+2*(x*y) from fun x y => by ring,
    sum_add_distrib,← mul_sum,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  linarith only [hc]

theorem mix_sum {α : Type} (k : ℕ) (t : Finset α) (F : α → R5 i → R5 j → ℝ) :
    mix k (fun a b => ∑ x ∈ t, F x a b) ≤ ∑ x ∈ t, mix k (F x) := by
  induction t using Finset.induction_on with
  | empty => simp [mix,av_const]
  | @insert x t hx ih =>
    simp only [sum_insert hx]
    exact (mix_add ..).trans (add_le_add le_rfl ih)

theorem mix_cond (k : ℕ) (f : R5 (s+i) → R5 j → ℝ) :
    mix k f = N 2 (fun a : R5 s => mix k (fun u : R5 i => f (join a u))) := by
  apply (sq_eq_sq₀ (mix_nn ..) (nn _ (fun _ => mix_nn ..))).mp
  rw [mix_sq,av_join (i := s) (j := i),← Real.rpow_two (N ..),N_pow (by norm_num)
    (fun _ => mix_nn ..)]
  simp_rw [Real.rpow_two,mix_sq]

theorem term_nn (a : R5 i) (ξ : R5 j) (β : ℤ) (x : ℝ) (p : ℕ) :
    0 ≤ productTerm a ξ β x p :=
  mul_nonneg (pos ..) (mul_nonneg ((norm_nonneg _).trans (ft_le 0 _)) (pos ..))

end
end CountingV3.Projected
