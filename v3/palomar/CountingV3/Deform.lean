module

public import CountingV3.Disc
public import CountingV3.Weighted

@[expose] public section


/-! The exact degree-eight deformation from Section 3, translated by
four places in the digit alphabet to avoid negative digits. At zero its
five nonzero weights lie on 2,...,6. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def A (z : ℂ) : ℂ :=
  (6994*z - 240*z^2 - 2587*z^3 + 22*z^4 + 1733*z^5 - 44*z^6 - 1344*z^7 + 376*z^8) *
    (100000:ℂ)⁻¹

def B (z : ℂ) : ℂ :=
  (24970*z - 6588*z^2 - 7310*z^3 + 3780*z^4 + 4206*z^5 - 2786*z^6 - 2810*z^7 + 2750*z^8) *
    (100000:ℂ)⁻¹

def deform (z : ℂ) : ℕ → ℂ
  | 0 | 8 => A z
  | 1 | 7 => B z
  | 2 | 6 => 1-B z
  | 3 | 5 => 1-A z
  | 4 => 1
  | _ => 0

theorem deform_analytic (d : ℕ) (z : ℂ) : AnalyticAt ℂ (fun u => deform u d) z := by
  have ha : AnalyticAt ℂ A z := by unfold A; fun_prop
  have hb : AnalyticAt ℂ B z := by unfold B; fun_prop
  unfold deform
  split <;> first | exact ha | exact hb | exact analyticAt_const |
    exact analyticAt_const.fun_sub ha | exact analyticAt_const.fun_sub hb

theorem coeff_analytic (s n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun u => coeff (deform u) s n) z := by
  induction s generalizing n with
  | zero => exact analyticAt_const
  | succ s ih => exact (deform_analytic _ z).fun_mul (ih _)

theorem sample_analytic (s : ℕ) (c : ℤ) (i : ZMod (5^s)) (z : ℂ) :
    AnalyticAt ℂ (fun u => sample (deform u) s c i) z := by
  unfold sample restricted
  refine Finset.analyticAt_fun_sum _ fun n _ => ?_
  exact (coeff_analytic s n z).fun_mul analyticAt_const

def offset : ℕ → ℕ
  | 0 => 0
  | s+1 => 2+10*offset s

theorem symbol_zero (x : ℝ) :
    symbol (deform 0) x = e (x*2) * digitProduct 1 x := by
  have hw : words 1 = range 5 := by decide +kernel
  rw [symbol,digitProduct,hw,mul_sum]
  simp only [← e_add]
  norm_num [sum_range_succ,deform,A,B]
  ring_nf

theorem poly_zero (s : ℕ) (x : ℝ) :
    poly (deform 0) s x = e (x*offset s) * digitProduct s x := by
  induction s generalizing x with
  | zero =>
    have hw : words 0 = {0} := by decide +kernel
    simp [offset,poly,coeff,digitProduct,hw]
  | succ s ih =>
    rw [poly_succ,symbol_zero,ih,show digitProduct (s+1) x =
      digitProduct 1 x * digitProduct s (10*x) by rw [add_comm,product_split,pow_one],offset]
    push_cast
    rw [show x*(2+10*offset s) = x*2 + 10*x*offset s by ring,e_add]
    ring

theorem sample_zero (s : ℕ) (c : ℤ) (i : ZMod (5^s)) :
    ‖sample (deform 0) s (c+offset s) i‖ = ‖transform s c i‖ := by
  let y := i.val / (10:ℝ)^s
  have he : sample (deform 0) s (c+offset s) i = e (y*offset s) * transform s c i := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ)^s ≠ 0)
    rw [sample,binary_filter,mul_left_comm ((2:ℂ)^s),filter_identity,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hf : ((i.val:ℝ)+5^s*v)/10^s = y + v/2^s := by
      unfold y
      rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]
      field_simp
    rw [hf,poly_zero,← mul_assoc,← e_add,← mul_assoc,← e_add]
    unfold y
    push_cast
    congr 2
    ring
  rw [he,norm_mul,norm_e,one_mul]

end
end CountingV3.Disc
