module

public import EvenPowerDigits.Explicit.LogSeries

@[expose] public section


namespace EvenPowerDigits.Appendix

noncomputable section

open Finset Real Explicit
open scoped Pointwise Classical

/-!
Rational cross products for the three 100-term logarithm evaluations.
The denominator at stage n is (1⋅3⋯(2n-1)) b^(2n).
-/

namespace Logarithms

def odds : ℕ → ℕ
  | 0 => 1
  | n+1 => odds n * (2*n+1)

def numerator (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => numerator a b n * (2*n+1) * b^2 + 2 * a^(2*n+1) * b * odds n

def denominator (b n : ℕ) := odds n * b^(2*n)

def S (z : ℝ) (n : ℕ) := 2 * ∑ i ∈ range n, z^(2*i+1)/(2*(i:ℝ)+1)

variable {a b p q : ℕ}

theorem odds_pos (n : ℕ) : 0 < odds n := by
  induction n with
  | zero => decide
  | succ n ih => rw [odds]; positivity

theorem denom_pos (hb : 0 < b) (n : ℕ) : (0:ℝ) < denominator b n := by
  have := odds_pos n
  unfold denominator
  positivity

theorem sum_eq (a : ℕ) (hb : 0 < b) (n : ℕ) :
    S ((a:ℝ)/b) n * denominator b n = numerator a b n := by
  induction n with
  | zero => simp [S,numerator]
  | succ n ih =>
    have hh : S ((a:ℝ)/b) (n+1) = S ((a:ℝ)/b) n +
        2*((a:ℝ)/b)^(2*n+1)/(2*(n:ℝ)+1) := by
      rw [S,S,sum_range_succ,mul_add,mul_div_assoc]
    have hd : denominator b (n+1) = denominator b n * (2*n+1) * b^2 := by
      rw [denominator,denominator,odds,mul_add 2 n 1,pow_add]
      ring
    rw [hh,hd,numerator,add_mul]
    push_cast
    rw [← mul_assoc,← mul_assoc,ih]
    congr 1
    rw [denominator,div_pow,pow_succ]
    push_cast
    have h : (0:ℝ) < b := by exact_mod_cast hb
    field_simp
    ring

theorem lower (a : ℕ) (hb : 0 < b) (hq : 0 < q)
    (h : p * denominator b 100 < q * numerator a b 100) :
    (p:ℝ) / q < S ((a:ℝ)/b) 100 := by
  rw [div_lt_iff₀ (by positivity),← mul_lt_mul_iff_left₀ (denom_pos hb 100),
    mul_right_comm (S _ _),sum_eq _ hb,mul_comm _ (q:ℝ)]
  exact_mod_cast h

theorem upper (a : ℕ) (hb : 0 < b) (hq : 0 < q)
    (h : q * numerator a b 100 < p * denominator b 100) :
    S ((a:ℝ)/b) 100 < (p:ℝ) / q := by
  rw [lt_div_iff₀ (by positivity),← mul_lt_mul_iff_left₀ (denom_pos hb 100),
    mul_right_comm (S _ _),sum_eq _ hb,mul_comm _ (q:ℝ)]
  exact_mod_cast h

end Logarithms

end
end EvenPowerDigits.Appendix
