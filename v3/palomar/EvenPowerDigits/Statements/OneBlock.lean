module

public import EvenPowerDigits.Statements.Masks
public import EvenPowerDigits.Reduction

@[expose] public section


namespace EvenPowerDigits.Statements

noncomputable section

open Finset Real
open scoped Pointwise Classical

/-! Proof with the precise shift bijection and the cutoff
⌊log₅ X⌋ + 2 from Section 5. -/

theorem largest_uniform {r : ℝ} (hr : 5/2 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, Dim.five.M j ≤ C * r^j := by
  have hp : 0 < r := by linarith
  have hl : Dim.five.M_sub.rate < log r := by
    change Dim.five.ν < _
    rw [Dim.five_rate]
    exact log_lt_log (by norm_num) hr
  obtain ⟨C,_,hC⟩ := Dim.five.M_sub.uniform (sub_pos.mpr hl)
  refine ⟨exp C,exp_pos _,fun j => (hC j).trans_eq ?_⟩
  rw [add_sub_cancel,exp_add,mul_comm (log r),exp_nat_mul,exp_log hp]

def base (δ : ℝ) : ℝ := 5/2 * (5:ℝ)^δ

theorem base_strict {δ : ℝ} (h : 0 < δ) : 5/2 < base δ :=
  lt_mul_of_one_lt_right (by norm_num) (one_lt_rpow (by norm_num) h)

theorem base_eq (δ : ℝ) : base δ = (5:ℝ)^(1-logb 5 2+δ) := by
  rw [base,rpow_add (by norm_num),rpow_sub (by norm_num),rpow_one,
    rpow_logb (by norm_num) (by norm_num) (by norm_num)]

theorem word_bound (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : ℤ,
      ((exceptional j u K).card : ℝ) ≤ C * (base δ)^j := by
  let r := base (δ/2)
  let R := base δ
  have hr : 5/2 < r := base_strict (by positivity)
  have he : r < R := by
    unfold r R base
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
      (by norm_num)
  have hp : 0 < r := by linarith
  have hR := hp.trans he
  obtain ⟨C,hC,hc⟩ := largest_uniform hr
  obtain ⟨B,hB,hb⟩ := Dim.absorb K hp he
  refine ⟨C*B*R/r,by positivity,fun j u => ?_⟩
  refine (family_upper _ _ _).trans ((mul_le_mul_of_nonneg_left (hc j) (by positivity)).trans ?_)
  have ha := hb (j+1)
  rw [Nat.cast_add,Nat.cast_one,pow_succ,pow_succ] at ha
  have hs : ((j:ℝ)+1)^K * (r^j*r) ≤ B*(R^j*R) :=
    (mul_le_mul_of_nonneg_right (show ((j:ℝ)+1)^K ≤ 1 + ((j:ℝ)+1)^K by linarith) (by positivity)).trans ha
  change _ ≤ C*B*R/r * R^j
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hs hC.le]

theorem cutoff_bound {X : ℝ} (hx : 2 ≤ X) (K : ℕ) :
    let l := ⌊logb 5 X⌋₊
    powerCount K ⌊X⌋₊ ≤ l+2+(exceptional (l+2) 0 K).card := by
  intro l
  have hX : (⌊X⌋₊:ℝ) < (5:ℝ)^(l+1) := by
    apply lt_of_le_of_lt (Nat.floor_le (by linarith))
    rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact (logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mp (Nat.lt_floor_add_one _)
  have hu : ⌊X⌋₊ < 5^(l+1) := by exact_mod_cast hX
  have hl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hh := reduction_nat (by omega : 1 ≤ l+2) K (⌊X⌋₊-1)
  have hp : Lift.period (l+2) = 4*5^(l+1) := rfl
  rw [ceil_period _ _ (by rw [hp];positivity),hp,Nat.div_eq_of_lt (by omega),
    zero_add,mul_one,← powerCount_succ,Nat.sub_add_cancel hl,← exceptional_zero_residue] at hh
  exact hh

theorem power_bound {ε : ℝ} (hε : 0 < ε) : CountingBound (1-logb 5 2+ε) := by
  intro K
  let r := base ε
  have hr : 2 ≤ r := le_trans (by norm_num) (base_strict hε).le
  have hp : 0 < r := by linarith
  obtain ⟨C,hC,h⟩ := word_bound K hε
  refine ⟨2+C*r^2,by positivity,fun X hx => ?_⟩
  let l := ⌊logb 5 X⌋₊
  let α := 1-logb 5 2+ε
  have hα : 0 < α := by
    have hh : logb 5 2 < 1 := by
      rw [logb_lt_iff_lt_rpow (by norm_num) (by norm_num),rpow_one]; norm_num
    unfold α
    linarith
  have hl : (l:ℝ) ≤ logb 5 X :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
  have hh : (l:ℝ)+2 ≤ 2*r^l := by
    have ht : l+1 ≤ 2^l := Nat.lt_pow_self (by decide)
    have ht' : (l:ℝ)+1 ≤ (2:ℝ)^l := by exact_mod_cast ht
    linarith only [ht',pow_le_pow_left₀ (by norm_num) hr l,Nat.cast_nonneg (α := ℝ) l]
  have hw : r^l ≤ X^α := by
    have he : r = (5:ℝ)^α := base_eq _
    rw [he,← Real.rpow_mul_natCast (by norm_num),mul_comm α,Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity)
      (by rw [← Real.rpow_natCast];exact (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hl)
      hα.le
  calc
    _ ≤ ((l+2+(exceptional (l+2) 0 K).card : ℕ):ℝ) := by exact_mod_cast cutoff_bound hx K
    _ ≤ 2*r^l + C*r^(l+2) := by push_cast; exact add_le_add hh (h _ _)
    _ = (2+C*r^2)*r^l := by rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end
end EvenPowerDigits.Statements
