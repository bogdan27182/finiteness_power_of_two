module

public import CountingV3.SumPrefixes
public import CountingV3.LowContraction

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted
variable {s i j w : ℕ}

def SupGrid := ∃ m M : ℕ, 0 < m ∧ Alphabet.Mesh m M (liftAbs m)
  (Slope.cost m / 10^m) (2.500032^m)

theorem lift_prod (x : ℝ) (i j : ℕ) {B : ℝ} (h : ∀ y, liftAbs j y ≤ B) :
    liftAbs (i+j) x ≤ liftAbs i x * B := by
  have he := lift_split i j x 0
  simp only [Nat.cast_zero,mul_zero,add_zero] at he
  rw [he,← weight_sum i j,sum_mul]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (weight_nonneg ..)

theorem sup_growth (h : SupGrid) : SupGrowth := by
  obtain ⟨m,M,hm,hM⟩ := h
  have hh (x : ℝ) : liftAbs m x ≤ 2.500032^m := by
    apply Alphabet.mesh hM (fun z => by simpa using CountingV3.lift_add m z 1)
      (div_nonneg (cost_nonneg _) (by positivity)) _ x
    intro u v
    have hh := (le_abs_self _).trans (Slope.lift_lip m u v)
    rw [div_mul_eq_mul_div]
    linarith
  refine ⟨3^m,one_le_pow₀ (by norm_num),fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x
    by_cases hs : s < m
    · exact (lift_max ..).trans ((pow_le_pow_right₀ (by norm_num) hs.le).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hs)
    refine (lift_prod x m r (ih r (by omega))).trans ?_
    rw [pow_add,mul_left_comm ((3:ℝ)^m)]
    exact mul_le_mul_of_nonneg_right (hh x) (by positivity)

theorem cut_phi (h : i ≤ s) (x : ℝ) (a : R5 s) :
    phi s x a ≤ 3^(s-i) * phi i x a.val := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,phi_cast,Slope.phi,mul_comm]
  exact lift_prod _ _ _ (lift_max _)

theorem peel {k : ℕ} (he : k = w+s) (j : ℕ) (d : R5 k) (v a : R5 s)
    (hv : (2:R5 k)^j*d = 10^w*(v.val:R5 k)) :
    phi k 0 (2^j*(a.val:R5 k)*d) = ∑ n ∈ range (2^w), weight w s n 0 *
      phi s (branch w s n 0) (a*v) := by
  subst k
  rw [mul_right_comm,hv,mul_assoc,← Nat.cast_mul,scale_eq (i := w) (j := s) (y := (a*v).val)
    (x := v.val*a.val) (by simp [mul_comm]),← Nat.cast_ofNat (n := 10),← Nat.cast_pow,← Nat.cast_mul,phi_cast]
  have h := lift_split w s 0 (a*v).val
  simpa only [Slope.phi,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,zero_add] using h

end
end CountingV3.Projected
