module

public import CountingV3.Boundary
public import EvenPowerDigits.Appendix.Interpolation

@[expose] public section


/-! Complex chord estimates by projection onto the direction of the
error. The argument of the character is measured in turns. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

def blend (t : ℝ) (x y : ℂ) := ((1-t:ℝ):ℂ)*x + (t:ℂ)*y

theorem norm_blend {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x y : ℂ) :
    ‖blend t x y‖ ≤ (1-t)*‖x‖+t*‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]

def direction (x : ℂ) := Complex.exp (-↑x.arg * Complex.I)

theorem project (x : ℂ) : ‖x‖ = (x * direction x).re := by
  have he : x * direction x = (‖x‖:ℂ) := by
    calc
      _ = ((‖x‖:ℂ)*Complex.exp (↑x.arg * Complex.I)) * direction x := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [direction,mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,mul_one]
  rw [he,Complex.ofReal_re]

theorem project_e (x : ℂ) (y : ℝ) : (e y * direction x).re = cos (2*π*y-x.arg) := by
  rw [e,direction,← Complex.exp_add,← add_mul,Complex.exp_re]
  simp [sub_eq_add_neg]

theorem e_lip (k a b : ℝ) :
    ‖e (k*a) - e (k*b)‖ ≤ 6.4 * |k| * |a-b| := by
  rw [project,sub_mul,Complex.sub_re,project_e,project_e]
  refine (le_abs_self _).trans ((abs_cos_sub_cos_le _ _).trans ?_)
  rw [sub_sub_sub_cancel_right,← mul_sub,← mul_sub,abs_mul,abs_mul k,
    abs_of_pos (by positivity : 0 < 2*π),← mul_assoc]
  have h : 2*π ≤ 6.4 := by nlinarith [Appendix.pi_sq]
  gcongr

theorem e_chord (k a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖e (k*((1-t)*a+t*b)) - blend t (e (k*a)) (e (k*b))‖ ≤ 5*k^2*(b-a)^2 := by
  let x := e (k*((1-t)*a+t*b)) - blend t (e (k*a)) (e (k*b))
  have chord (u v A B : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) (hab : A ≤ B) :
      cos (u*A+v*B) - (u*cos A+v*cos B) ≤ (B-A)^2/8 := by
    have h := Appendix.interpolate (f := cos) (f' := fun x => -sin x) (f'' := fun x => -cos x)
      hab hu hv hs continuous_cos.continuousOn (fun s _ => hasDerivAt_cos s)
      (fun s _ => (hasDerivAt_sin s).neg) zero_le_one
      (fun s _ => by simpa using abs_cos_le_one s)
    simpa using (le_abs_self _).trans h
  let A := 2*π*(k*a)-x.arg
  let B := 2*π*(k*b)-x.arg
  have hu := sub_nonneg.mpr ht.2
  have h : cos ((1-t)*A+t*B) - ((1-t)*cos A+t*cos B) ≤ (B-A)^2/8 := by
    rcases le_total A B with h|h
    · exact chord _ _ _ _ hu ht.1 (by ring) h
    · rw [add_comm,add_comm ((1-t)*cos A),← neg_sub A B,neg_sq]
      exact chord _ _ _ _ ht.1 hu (by ring) h
  rw [project]
  change (x*direction x).re ≤ _
  have hx : (x*direction x).re = cos ((1-t)*A+t*B) - ((1-t)*cos A+t*cos B) := by
    conv => lhs; arg 1; lhs; unfold x blend
    rw [sub_mul,add_mul,mul_assoc,mul_assoc (t:ℂ),Complex.sub_re,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,project_e,project_e,project_e]
    unfold A B
    ring_nf
  rw [hx]
  refine h.trans ?_
  rw [show B-A = (2*π)*k*(b-a) by unfold A B; ring,mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right Appendix.pi_sq.le
    (mul_nonneg (sq_nonneg k) (sq_nonneg (b-a)))]

theorem chord_sum {ι : Type} (s : Finset ι) (w : ι → ℂ) (k : ι → ℝ)
    (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(∑ i ∈ s, w i * e (k i*((1-t)*a+t*b))) -
      blend t (∑ i ∈ s, w i * e (k i*a)) (∑ i ∈ s, w i * e (k i*b))‖ ≤
    (∑ i ∈ s, ‖w i‖ * (k i)^2) * (5*(b-a)^2) := by
  rw [blend,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_left_comm _ (w i),mul_left_comm (t:ℂ) (w i),← mul_add,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (e_chord (k i) a b ht) (norm_nonneg (w i))).trans ?_
  exact le_of_eq (by ring)

end
end CountingV3.Disc
