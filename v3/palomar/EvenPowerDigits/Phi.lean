module

public import EvenPowerDigits.Linear

@[expose] public section


/-! Transform of a single decimal digit and a bound for the sum of
the two possible absolute values in a transfer step. -/

namespace EvenPowerDigits

open Finset

noncomputable def phi (u : ℝ) :=
  (1 + 2 * Real.cos (2*Real.pi*u) + 2 * Real.cos (4*Real.pi*u)) / 5

theorem phi_poly (u : ℝ) : phi u =
    (4 * Real.cos (2*Real.pi*u)^2 + 2 * Real.cos (2*Real.pi*u) - 1) / 5 := by
  rw [phi, show 4*Real.pi*u = 2*(2*Real.pi*u) by ring, Real.cos_two_mul]
  ring

theorem phi_pair (u : ℝ) : |phi u| + |phi (u+1/2)| ≤ 6/5 := by
  rw [phi_poly, phi_poly, show 2*Real.pi*(u+1/2) = 2*Real.pi*u + Real.pi by ring,
    Real.cos_add_pi]
  have hc := abs_le.mp (Real.abs_cos_le_one (2*Real.pi*u))
  generalize Real.cos (2*Real.pi*u) = x at *
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_add,add_max, max_le_iff]
  constructor <;> constructor <;> nlinarith [sq_nonneg x]

private theorem pair (x : ℝ) :
    e (-x) + e x = 2 * (Real.cos (2*Real.pi*x) : ℂ) := by
  unfold e
  rw [mul_neg,Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.sin_neg,Complex.cos_neg,Complex.ofReal_cos]
  ring

theorem digit_transform (u : ℝ) :
    ‖∑ d ∈ range 5, e (d*u)‖ = 5 * |phi u| := by
  have he : ∑ d ∈ range 5, e (d*u) =
      e (2*u) * ((5:ℂ) * (phi u : ℂ)) := by
    have hh : (5:ℂ) * (phi u : ℂ) =
        e (-(2*u)) + e (-u) + 1 + e u + e (2*u) := by
      have h := pair (2*u)
      rw [show 2*Real.pi*(2*u) = 4*Real.pi*u by ring] at h
      unfold phi
      have hu := pair u
      push_cast at h hu ⊢
      linear_combination -h - hu
    rw [hh]
    simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_succ, zero_mul,
      zero_add,e_zero,mul_add,mul_one,← e_add]
    ring_nf
    simp
    ring
  rw [he,norm_mul,norm_e,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp

theorem phi_le_one (u : ℝ) : |phi u| ≤ 1 := by
  have h := norm_sum_le (range 5) (fun d : ℕ => e (d*u))
  rw [digit_transform] at h
  simp at h
  linarith

end EvenPowerDigits
