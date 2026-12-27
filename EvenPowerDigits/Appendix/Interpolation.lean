module

public import EvenPowerDigits.Appendix.Samples
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section


/-! Interpolate the signed function, before taking its absolute value. -/

namespace EvenPowerDigits.Appendix

open Set Real

variable {a b x u v K : ℝ} {f f' f'' : ℝ → ℝ}

theorem barycentric (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*a+v*b = x := by
  have hp := sub_pos.mpr hab
  refine ⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hx.2) hp.le,
    div_nonneg (sub_nonneg.mpr hx.1) hp.le,?_,?_⟩ <;> field_simp <;> ring

private theorem quadratic (K x : ℝ) :
    HasDerivAt (fun y : ℝ => K/2*y^2) (K*x) x := by
  convert ((hasDerivAt_id' x).pow 2).const_mul (K/2) using 1 <;> try rfl
  push_cast
  ring

/-- On a closed interval with two derivatives in its interior. -/
theorem interpolate (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f' (f'' t) t)
    (hk : 0 ≤ K) (hm : ∀ t ∈ Ioo a b, |f'' t| ≤ K) :
    |f (u*a+v*b) - (u*f a+v*f b)| ≤ K*(b-a)^2/8 := by
  have hc₀ : ContinuousOn (fun t : ℝ => K/2*t^2) (Icc a b) := by fun_prop
  have h₁ : ConvexOn ℝ (Icc a b) (fun t => K/2*t^2 + f t) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => K*t + f' t)
      (f'' := fun t => K + f'' t) (convex_Icc _ _) (hc₀.add hc) ?_ ?_ ?_
    all_goals rw [interior_Icc]; intro t ht
    · exact ((quadratic K t).add (hf t ht)).hasDerivWithinAt
    · simpa using! (((hasDerivAt_id' t).const_mul K).add (hd t ht)).hasDerivWithinAt
        (s := Ioo a b)
    · linarith [(abs_le.mp (hm t ht)).1]
  have h₂ : ConvexOn ℝ (Icc a b) (fun t => K/2*t^2 - f t) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => K*t - f' t)
      (f'' := fun t => K - f'' t) (convex_Icc _ _) (hc₀.sub hc) ?_ ?_ ?_
    all_goals rw [interior_Icc]; intro t ht
    · exact ((quadratic K t).sub (hf t ht)).hasDerivWithinAt
    · simpa using! (((hasDerivAt_id' t).const_mul K).sub (hd t ht)).hasDerivWithinAt
        (s := Ioo a b)
    · exact sub_nonneg.mpr (abs_le.mp (hm t ht)).2
  have ha := h₁.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hu hv hs
  have hb := h₂.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hu hv hs
  simp only [smul_eq_mul] at ha hb
  have hq : u*(K/2*a^2)+v*(K/2*b^2) - K/2*(u*a+v*b)^2 ≤ K*(b-a)^2/8 := by
    rw [show v = 1-u by linarith]
    nlinarith only [mul_nonneg (mul_nonneg hk (sq_nonneg (b-a))) (sq_nonneg (u-1/2))]
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hq]

theorem pi_sq : 4*π^2 < 40 := by
  have hp := pi_bounds.1
  unfold π₀ at hp
  nlinarith [pi_pos]

theorem cos_linear (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    |cos (2*π*k*(u*a+v*b-t)) -
      (u*cos (2*π*k*(a-t)) + v*cos (2*π*k*(b-t)))| ≤
        k^2*(5*(b-a)^2) := by
  have ha : 2*π*k*(a-t) ≤ 2*π*k*(b-t) := by gcongr
  have h := interpolate (f := cos) (f' := fun x => -sin x) (f'' := fun x => -cos x)
    ha hu hv hs continuous_cos.continuousOn (fun s _ => hasDerivAt_cos s)
    (fun s _ => (hasDerivAt_sin s).neg) zero_le_one
    (fun s _ => by simpa using abs_cos_le_one s)
  rw [show 2*π*k*(u*a+v*b-t) = u*(2*π*k*(a-t))+v*(2*π*k*(b-t)) by
    linear_combination 2*π*k*t*hs]
  have hi := mul_le_mul_of_nonneg_right pi_sq.le (mul_nonneg (sq_nonneg k) (sq_nonneg (b-a)))
  exact h.trans (by linarith only [hi])

end EvenPowerDigits.Appendix
