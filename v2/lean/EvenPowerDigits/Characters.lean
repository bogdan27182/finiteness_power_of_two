import EvenPowerDigits.ClassSum

/-! Additive characters with real arguments and with 5-power denominators. -/

namespace EvenPowerDigits

open Finset

noncomputable def e (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem e_sub (x y : ℝ) : e (x-y) = e x / e y := by
  simp only [e, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

theorem e_nat (x : ℝ) (n : ℕ) : e (x*n) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

@[simp] theorem e_int (a : ℤ) : e (a:ℝ) = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

theorem e_eq_one {x : ℝ} : e x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k,?_⟩
    have h' := congrArg Complex.im hk
    simp at h'
    apply mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
    linarith
  · rintro ⟨k,rfl⟩
    exact e_int k

theorem cos_sum_le (A : Finset ℕ) (x : ℕ → ℝ) (u : ℝ) :
    |∑ m ∈ A, Real.cos (2 * Real.pi * x m + u)| ≤ ‖∑ m ∈ A, e (x m)‖ := by
  let c := Complex.exp ((u : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h := Complex.abs_re_le_norm ((∑ m ∈ A, e (x m)) * c)
  rw [norm_mul, hc, mul_one, sum_mul, Complex.re_sum] at h
  convert h using 2
  congr 1
  funext m
  unfold e c
  rw [← Complex.exp_add, Complex.exp_re]
  simp

noncomputable def chi (w : ℕ) (a : ℤ) : ℂ := e (a / 5^w)

@[simp] theorem norm_chi (w : ℕ) (a : ℤ) : ‖chi w a‖ = 1 := norm_e _

theorem chi_add (w : ℕ) (a b : ℤ) : chi w (a+b) = chi w a * chi w b := by
  simp only [chi, Int.cast_add, add_div, e_add]

theorem chi_congr {w : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD 5^w]) : chi w a = chi w b := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a + 5^w*k by omega, chi_add]
  have he : chi w (5^w*k) = 1 := by
    unfold chi
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity), e_int]
  rw [he, mul_one]

theorem chi_shift (v q : ℕ) (a : ℤ) : chi (v+q) (5^v*a) = chi q a := by
  unfold chi
  push_cast
  rw [pow_add, mul_div_mul_left _ _ (by positivity)]

/-- Quadratic sum after changing variables to the decimal word X. -/
noncomputable def quadratic (w q : ℕ) (V A B : ℤ) : ℂ :=
  ∑ X ∈ fiber w V, chi q (A*(X:ℤ)^2) * chi w (B*X)

/-- Cancellation with a specified supremum rate. -/
abbrev QuadraticWith (Λ g C : ℝ) : Prop :=
  ∀ w q : ℕ, 1 ≤ q → q ≤ w → ∀ V A B : ℤ, ¬ 5 ∣ A →
    ‖quadratic w q V A B‖ ≤ C * 2.500012^w * Λ^(w-q) * g^(q/2)

def QuadraticAt (Λ g : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ QuadraticWith Λ g C

/-- The elementary rate suffices for Theorems 1.1 and 1.2. -/
abbrev QuadraticBound := QuadraticAt (6/5)

end EvenPowerDigits
