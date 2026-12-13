import EvenPowerDigits.Higher.Results
import EvenPowerDigits.Search.Fraction

/-! A solution gives a uniformly positive contribution to every
normalized fourth moment in Section 9. -/

namespace EvenPowerDigits.Questions

open Finset Higher

variable {m x a b : ℕ}

theorem fractional_digits (hx : admissible x) (j : ℕ) :
    9 * (x % 10^j) + 4 ≤ 4 * 10^j :=
  Search.passesLow.fraction (fun i _ => hx i)

theorem fraction (hx : admissible x) (j : ℕ) :
    Int.fract ((x:ℝ)/10^j) ∈ Set.Icc (0:ℝ) (4/9) := by
  refine ⟨Int.fract_nonneg _,?_⟩
  have he := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := x) (n := 10^j)
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  rw [he,div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (9:ℝ) * (x%10^j : ℕ) + 4 ≤ 4 * 10^j := by exact_mod_cast fractional_digits hx j
  linarith

noncomputable def lower := Real.cos (4*Real.pi/9)

theorem lower_pos : 0 < lower :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem rotate {y : ℝ} (hy : Int.fract y ∈ Set.Icc (0:ℝ) (4/9)) :
    lower ≤ (e (-2/9) * e y).re := by
  have he : e (Int.fract y) = e y := by
    rw [Int.fract,e_sub,e_int,div_one]
  rw [← he,← e_add,e,Complex.exp_ofReal_mul_I_re,← Real.cos_abs]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_le]
  have hl := mul_le_mul_of_nonneg_left hy.1 Real.pi_pos.le
  have hu := mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le
  constructor <;> linarith only [hl,hu]

theorem norm_Z_lower (hm : admissible (2^m)) (hab : a ≤ b) :
    lower ≤ ‖Z a b m‖ := by
  have h₀ : (0:ℝ) < ((b-a+1:ℕ):ℝ) := by positivity
  have hu : lower * ((b-a+1:ℕ):ℝ) ≤ (e (-2/9)*raw a b m).re := by
    rw [raw,mul_sum,Complex.re_sum]
    calc
      _ = ∑ _j ∈ Ico a (b+1), lower := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show b+1-a=b-a+1 by omega,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        apply rotate
        simpa using fraction hm j
  rw [Z,norm_div,Complex.norm_natCast,le_div_iff₀ h₀]
  exact hu.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_e,one_mul]))

theorem contribution {E : Finset ℕ} (he : m ∈ E) (hm : admissible (2^m)) (hab : a ≤ b) :
    lower^4 ≤ ∑ t ∈ E, ‖Z a b t‖^4 :=
  (pow_le_pow_left₀ lower_pos.le (norm_Z_lower hm hab) _).trans
    (single_le_sum (f := fun t => ‖Z a b t‖^4) (fun _ _ => by positivity) he)

end EvenPowerDigits.Questions
