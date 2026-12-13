import EvenPowerDigits.Spectrum.Expansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace EvenPowerDigits.Spectrum

open Finset MeasureTheory

variable {h : ℕ}

noncomputable def hat (h : ℕ) (u : ℤ) :=
  ∫ x in (0:ℝ)..1, product h x * e (-(u:ℝ)*x)

theorem e_integral (u : ℤ) :
    (∫ x in (0:ℝ)..1, e ((u:ℝ)*x)) = if u = 0 then 1 else 0 := by
  by_cases hu : u = 0
  · simp [hu]
  let c : ℂ := ↑(2*Real.pi*(u:ℝ))*Complex.I
  have hc : c ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    exact mul_ne_zero (by positivity) (by exact_mod_cast hu)
  have he : Complex.exp c = 1 := e_int u
  have he' : (fun x : ℝ => e ((u:ℝ)*x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold c e
    push_cast
    ring_nf
  rw [if_neg hu,he',integral_exp_mul_complex hc]
  simp [he]

theorem hat_expansion (h : ℕ) (u : ℤ) :
    hat h u = ∑ s : Code h, if key s = u then weight s else 0 := by
  let g (s : Code h) (x : ℝ) := weight s * e (((key s - u:ℤ):ℝ)*x)
  have hc (s : Code h) : Continuous (g s) := by unfold g e; fun_prop
  have he (x : ℝ) : product h x * e (-(u:ℝ)*x) = ∑ s : Code h, g s x := by
    rw [expansion,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [g]
    rw [mul_assoc,← e_add,Int.cast_sub,sub_mul,neg_mul,sub_eq_add_neg]
  unfold hat
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun s _ => (hc s).intervalIntegrable _ _)]
  refine sum_congr rfl fun s _ => ?_
  unfold g
  rw [intervalIntegral.integral_const_mul,e_integral]
  simp [sub_eq_zero,mul_ite]

theorem hat_key (s : Code h) : hat h (key s) = weight s := by
  rw [hat_expansion]
  simp [(key_injective h).eq_iff]

theorem constant_term (h : ℕ) : hat h 0 = 1 := by
  rw [← zero_key h,hat_key,zero_weight]

theorem mean (h : ℕ) : (∫ x in (0:ℝ)..1, product h x) = 1 := by
  simpa [hat] using constant_term h

theorem absent {u : ℤ} (hu : u ∉ univ.image (key (h := h))) : hat h u = 0 := by
  rw [hat_expansion]
  exact sum_eq_zero fun s hs => if_neg (fun he => hu (mem_image.mpr ⟨s,hs,he⟩))

theorem total (h : ℕ) : ∑' u : ℤ, ‖hat h u‖ = 3.295^h := by
  rw [tsum_eq_sum (s := univ.image (key (h := h))) (fun _ hu => by rw [absent hu,norm_zero]),
    sum_image (key_injective h).injOn]
  simp_rw [hat_key]
  exact total_mass h

theorem real_mean (h : ℕ) :
    (∫ x in (0:ℝ)..1, testProduct digitPolynomial h x) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,← mean h]
  exact intervalIntegral.integral_ofReal.symm

theorem product_one (x : ℝ) : product 1 x = digitPolynomial x := by
  simp [product,testProduct]

/-- Lemma 4.3, using the defining integrals of the Fourier coefficients. -/
theorem digit_test :
    (∫ x in (0:ℝ)..1, digitPolynomial x) = 1 ∧
    (∑' u : ℤ, ‖∫ x in (0:ℝ)..1, (digitPolynomial x:ℂ)*e (-(u:ℝ)*x)‖) = 3.295 ∧
    (∀ x, 0.0019409060152 ≤ digitPolynomial x) ∧
    (∀ x, InArcs x → 2.0077402934987 ≤ digitPolynomial x) := by
  refine ⟨?_,?_,Appendix.circle_lower,Appendix.arcs_lower⟩
  · simpa [testProduct] using real_mean 1
  simpa only [hat,product_one,pow_one] using total 1

end EvenPowerDigits.Spectrum
