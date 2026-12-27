import EvenPowerDigits.Spectrum.Valuation
import EvenPowerDigits.Spectrum.Rates

namespace EvenPowerDigits.Spectrum

open Finset
open scoped Classical

variable {h : ℕ}

theorem split_code (f : Code h → ℂ) :
    ∑ s, f s = f (fun _ => none) + ∑ i : Fin h, ∑ s with Starts s i, f s := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin h)))]
  let z : Code h := fun _ => none
  have he : f z = ∑ s, if s = z then f s else 0 := by simp
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = z
  · subst s
    have hz (i : Fin h) : ¬Starts z i := fun hi => hi.1 rfl
    simp [hz]
  · have hn : key s ≠ 0 := fun hy => hs (key_injective h (hy.trans (zero_key h).symm))
    obtain ⟨i,hi⟩ := (starts_iff s).mpr hn
    have hx (j : Fin h) : Starts s j ↔ j = i :=
      ⟨fun hj => starts_unique hj hi,fun he => he.symm ▸ hi⟩
    simp [hs,hx]

theorem groups_expansion (h : ℕ) (x : ℝ) :
    product h x = 1 + ∑ i : Fin h, ∑ u ∈ group i, hat h u * e ((u:ℝ)*x) := by
  rw [expansion,split_code,zero_key,zero_weight,Int.cast_zero,zero_mul,e_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [group,sum_image (key_injective h).injOn]
  simp_rw [hat_key]

theorem error (A : Finset ℕ) (x : ℕ → ℝ) (M : Fin h → ℝ)
    (hc : ∀ i : Fin h, ∀ u ∈ group i, ‖∑ m ∈ A, e ((u:ℝ)*x m)‖ ≤ M i) :
    |(∑ m ∈ A, testProduct digitPolynomial h (x m)) - A.card| ≤
      ∑ i : Fin h, (3.295-1)*3.295^(h-i.val-1)*M i := by
  have he : (∑ m ∈ A, product h (x m)) - (A.card:ℂ) =
      ∑ i : Fin h, ∑ u ∈ group i, hat h u * (∑ m ∈ A, e ((u:ℝ)*x m)) := by
    simp_rw [groups_expansion]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_sub_cancel_left,sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm]; simp_rw [mul_sum]
  have hv := norm_sum_le (univ : Finset (Fin h))
    (fun i => ∑ u ∈ group i, hat h u * (∑ m ∈ A, e ((u:ℝ)*x m)))
  rw [← he] at hv
  simp only [product,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hv
  refine hv.trans (sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_))
  rw [← group_mass,sum_mul]
  exact sum_le_sum fun u hu => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc i u hu) (by positivity)

theorem e_sum_le (A : Finset ℕ) (x : ℕ → ℝ) {M : ℝ}
    (h : ∀ u : ℝ, |∑ m ∈ A, Real.cos (2*Real.pi*x m+u)| ≤ M) :
    ‖∑ m ∈ A, e (x m)‖ ≤ M := by
  let z := ∑ m ∈ A, e (x m)
  have he : z * Complex.exp (↑(-z.arg)*Complex.I) = ↑‖z‖ := by
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,← div_eq_mul_inv,
      div_eq_iff (Complex.exp_ne_zero _)]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hr := congrArg Complex.re he
  unfold z at hr
  rw [sum_mul,Complex.re_sum,Complex.ofReal_re] at hr
  simp only [e,← Complex.exp_add,← add_mul,← Complex.ofReal_add,Complex.exp_ofReal_mul_I_re] at hr
  exact hr.ge.trans ((le_abs_self _).trans (h _))

end EvenPowerDigits.Spectrum
