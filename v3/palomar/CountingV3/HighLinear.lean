module

public import CountingV3.HighArguments

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n : ℕ}

theorem change_unit (hn : 0 < n) {p : R5 n} (hp : IsUnit p)
    {t : R5 n} (ht : (5:R5 n) ∣ t) (x : R5 n) : IsUnit (p+t*x) := by
  obtain ⟨z,rfl⟩ := ht
  rw [mul_assoc]
  exact unit_perturb hn hp _

/-- All six invertible coefficients of the row arise at the same
base point. Only the coefficient of q in the second lift is unrestricted. -/
theorem affine_arguments (hn : 0 < n) {z : R5 n} (hz : z*z = 0)
    {a p t L : R5 n} (ha : IsUnit a) (hp : IsUnit p)
    (ht : (5:R5 n) ∣ t) (hL : IsUnit L) (V b y : R5 n) :
    ∃ (A B C E H T : (R5 n)ˣ) (J : R5 n), ∀ v q u : R5 n,
      fArg a p t (V+z*v) (y+z*u) = fArg a p t V y +
        z*(A.val*v+B.val*u) ∧
      mArg p t L (V+z*v) (b+z*q) = mArg p t L V b +
        z*(H.val*v+T.val*q) ∧
      gArg a p t L (V+z*v) (b+z*q) (y+z*u) = gArg a p t L V b y +
        z*(C.val*v+J*q+E.val*u) := by
  have h₁ := change_unit hn ha ht y
  have h₂ := change_unit hn hp ht V
  have h₃ : IsUnit (L+b*t*((p+t*V)⁻¹)^2) := by
    rw [mul_comm b,mul_assoc]
    exact change_unit hn hL ht _
  have h₄ := change_unit hn (hL.mul hp) ht (L*V-b*(p+t*V)⁻¹)
  have h₅ : IsUnit (L-b*t*((p+t*V)⁻¹)^2) := by
    rw [mul_comm b,mul_assoc,sub_eq_add_neg,← mul_neg]
    exact change_unit hn hL ht _
  have h₆ : IsUnit (p+t*V)⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h₂)
  refine ⟨h₁.unit,h₂.unit,(h₁.mul h₃).unit,h₄.unit,h₅.unit,h₆.unit,
    -((a+t*y)*(p+t*V)⁻¹),fun v q u => ?_⟩
  refine ⟨f_linear hz ..,m_linear hz p t L V b v q h₂,?_⟩
  rw [g_linear hz _ _ _ _ _ _ _ _ _ _ h₂,sub_eq_add_neg ((a+t*y)*_ *v),← neg_mul]
  rfl

theorem row_mod {r m : ℕ} (hm : 0 < m) (hr : r ≤ m)
    {a p L : R5 (m+r)} (ha : IsUnit a) (hp : IsUnit p)
    (hL : IsUnit L) (V b y : R5 (m+r)) {s : ℕ} (hs : 0 < s) :
    ∃ (A B C E H T : (R5 (m+r))ˣ) (J : R5 (m+r)), ∀ v q u : R5 (m+r),
      fArg a p (10^s) (V+5^m*v) (y+5^m*u) = fArg a p (10^s) V y +
        5^m*(A.val*v+B.val*u) ∧
      mArg p (10^s) L (V+5^m*v) (b+5^m*q) = mArg p (10^s) L V b +
        5^m*(H.val*v+T.val*q) ∧
      gArg a p (10^s) L (V+5^m*v) (b+5^m*q) (y+5^m*u) = gArg a p (10^s) L V b y +
        5^m*(C.val*v+J*q+E.val*u) :=
  affine_arguments (by omega) (square_zero hr) ha hp
    ((show (5:R5 (m+r)) ∣ 10 from ⟨2,by norm_num⟩).trans (dvd_pow_self _ hs.ne')) hL V b y

end
end CountingV3.Projected
