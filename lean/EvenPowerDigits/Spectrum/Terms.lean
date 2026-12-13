import EvenPowerDigits.Appendix.Polynomial
import EvenPowerDigits.Characters

/-! The 17 frequencies and complex amplitudes in one digit test. -/

namespace EvenPowerDigits.Spectrum

open Finset Real

abbrev Letter := Option (Fin 8 × Bool)

def freq : Letter → ℤ
  | none => 0
  | some (i,b) => if b then frequency i else -(frequency i:ℤ)

noncomputable def amp : Letter → ℂ
  | none => 1
  | some (i,b) => (EvenPowerDigits.coefficient i:ℂ)/2000 *
      e (-(freq (some (i,b)):ℝ)*(89/400))

theorem freq_injective : Function.Injective freq := by
  intro a b
  revert a b
  decide +kernel

theorem freq_abs (a : Letter) : |freq a| ≤ 40 := by
  revert a
  decide +kernel

theorem freq_unit (a : Letter) (ha : a ≠ none) : ¬ 25 ∣ freq a := by
  revert a
  decide +kernel

theorem amp_norm (i : Fin 8) (b : Bool) :
    ‖amp (some (i,b))‖ = |(EvenPowerDigits.coefficient i:ℝ)|/2000 := by
  rw [amp,norm_mul,norm_e,mul_one,norm_div,Complex.norm_intCast]
  norm_num

theorem mass_letters : ∑ d : Letter, ‖amp d‖ = 3.295 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,amp,norm_one]
  simp_rw [Fintype.sum_bool,amp_norm]
  rw [sum_add_distrib,← sum_div,Grid.mass]
  norm_num

theorem mass_nonzero : ∑ d : Letter, (if d ≠ none then ‖amp d‖ else 0) = 2.295 := by
  have h := mass_letters
  rw [Fintype.sum_option,amp,norm_one] at h
  simp only [Fintype.sum_option,ne_eq,not_true_eq_false,if_false,reduceCtorEq,
    not_false_eq_true,if_true,zero_add]
  linarith

theorem pair_e (x : ℝ) : e x + e (-x) = 2*(cos (2*π*x):ℂ) := by
  unfold e
  rw [mul_neg,Complex.ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,
    Complex.sin_neg,Complex.ofReal_cos]
  ring

theorem pair (x : ℝ) (i : Fin 8) :
    (∑ b : Bool, amp (some (i,b)) * e ((freq (some (i,b)):ℝ)*x)) =
    (EvenPowerDigits.coefficient i:ℂ)*(cos (2*π*frequency i*(x-89/400)):ℂ)/1000 := by
  rw [Fintype.sum_bool,amp,amp,mul_assoc,mul_assoc,← e_add,← e_add]
  simp only [freq,if_true,Bool.false_eq_true,if_false,Int.cast_natCast,Int.cast_neg]
  rw [← mul_add,show -(frequency i:ℝ)*(89/400) + frequency i*x = frequency i*(x-89/400) by ring,
    show - -(frequency i:ℝ)*(89/400) + -(frequency i:ℝ)*x = -(frequency i*(x-89/400)) by ring,
    pair_e,← mul_assoc]
  ring_nf

theorem digit_expansion (x : ℝ) :
    (digitPolynomial x:ℂ) = ∑ d : Letter, amp d * e ((freq d:ℝ)*x) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp_rw [pair]
  rw [amp,freq,Int.cast_zero,zero_mul,e_zero,mul_one,digitPolynomial,← sum_div]
  push_cast
  rfl

end EvenPowerDigits.Spectrum
