module

public import CountingV3.Renewal

@[expose] public section


/-! The finite Fourier comparison for the renewal step. Only the odd
characters remain when two successive resolutions are subtracted. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def asComplex (w : ℕ → ℝ) (d : ℕ) := (w d : ℂ)

theorem coeff_cast (w : ℕ → ℝ) (s n : ℕ) :
    coeff (asComplex w) s n = ↑(coeff w s n : ℝ) := by
  induction s generalizing n with
  | zero => simp [coeff]
  | succ s ih => rw [coeff,coeff,ih,Complex.ofReal_mul]; rfl

theorem mass_fourier (w : ℕ → ℝ) (s : ℕ) (c : ℤ) :
    (2:ℝ)^s * mass w s c =
      ∑ v ∈ range (2^s),
        (e (-(c:ℝ)*v/2^s) * poly (asComplex w) s (v/2^s)).re := by
  have h := binary_filter (asComplex w) s c 0
  have he : restricted (asComplex w) s c 0 = (mass w s c : ℂ) := by
    simp [restricted,mass,coeff_cast]
  rw [he] at h
  have h' := congrArg Complex.re h
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.re_sum] at h'
  simpa only [zero_add] using h'

theorem symbol_integer (w : ℕ → ℝ) (n : ℕ) :
    symbol (asComplex w) n = (total w:ℂ) := by
  rw [symbol,total,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show (n:ℝ)*d = ↑((n:ℤ)*d) by push_cast; rfl,e_int,mul_one]
  rfl

def oddMass (w : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ range (2^k), ‖poly (asComplex w) (k+1) ((1+2*n)/2^(k+1))‖

theorem odd_bound (w : ℕ → ℝ) (k : ℕ) (c : ℤ) :
    2^(k+1) * mass w (k+1) c ≤
      total w * (2^k * mass w k c) + oddMass w k := by
  rw [mass_fourier,mass_fourier,pow_succ' (2:ℕ),split_range _ _ (by decide),
    sum_range_succ,sum_range_succ,sum_range_zero,zero_add,mul_sum,oddMass]
  apply add_le_add
  · refine sum_le_sum fun n _ => le_of_eq ?_
    have he : (↑(0+2*n:ℕ):ℝ) / 2^(k+1) = n/2^k := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [mul_div_assoc,he,mul_div_assoc,poly_top,show (10:ℝ)^k * (n/2^k) = ↑(5^k*n:ℕ) by
      rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]; push_cast; field_simp,
      symbol_integer,mul_left_comm,Complex.re_ofReal_mul]
  · refine sum_le_sum fun n _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_e,one_mul]
    push_cast
    exact le_rfl

/-- This is the comparison in Appendix A with k+1 binary places.
The odd sum is left unnormalized to avoid division by the mass. -/
def FourierTest (w : ℕ → ℂ) (β : ℝ) (k : ℕ) : Prop :=
  let W := total (sq w)
  W/2 ≤ β^2 ∧ oddMass (sq w) k ≤ 2^(k+1) * ((β^2-W/2)*(β^2)^k)

theorem renewal_of_fourier {w : ℕ → ℂ} {β : ℝ} {k : ℕ} (ht : FourierTest w β k) :
    SecondTest w β k := by
  refine ⟨ht.1,fun c => ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(k+1))
  refine (odd_bound _ _ _).trans ((add_le_add le_rfl ht.2).trans (le_of_eq ?_))
  rw [pow_succ]
  ring

end
end CountingV3.Disc
