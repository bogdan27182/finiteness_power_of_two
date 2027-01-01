module

public import EvenPowerDigits.Counting

@[expose] public section


/-! The two choices of second block from Theorem 1.2 and Remark 4.4.
Only the upper estimate for the shifted sets is needed for Theorem 1.1. -/

namespace EvenPowerDigits

open Finset Filter

def topIndex (J : ℕ) := 2 * (J - J / 2) + J / 2

def blocks (height : ℕ → ℕ) (l : ℕ) : Finset ℕ :=
  let J := l+1
  let b := topIndex J
  range J ∪ Ico (b - (2 * height J + 1)) b

def shortHeight (J : ℕ) := J / 2 / 20
def fullHeight (J : ℕ) := 3 * (J / 2) / 50

theorem blocks_size (height : ℕ → ℕ) (l : ℕ) :
    (blocks height l).card ≤ 2*(l+1) := by
  have hs : blocks height l ⊆ range (topIndex (l+1)) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have h := mem_range.mp hi
      apply mem_range.mpr
      unfold topIndex
      omega
    · exact mem_range.mpr (mem_Ico.mp hi).2
  exact (card_le_card hs).trans (by rw [card_range]; unfold topIndex; omega)

/-- The upper estimate just before substituting the value of h in Section 4. -/
def BlockEstimate (height : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ,
    ((tested l (blocks height l) τ).card : ℝ) ≤
      C * 2.500012^(l+1) / 2.007^(height (l+1))

noncomputable def blockExponent (δ : ℝ) :=
  Real.log 2.500012 / Real.log 5 - δ * (Real.log 2.007 / Real.log 5)

theorem blocks_uniform {height : ℕ → ℕ} {δ : ℝ}
    (hh : ∀ l : ℕ, δ * l ≤ (height (l+1) : ℝ) + 1)
    (hu : BlockEstimate height) :
    UniformEstimate (blocks height) ((5:ℝ) ^ blockExponent δ) := by
  obtain ⟨C,hC,hu⟩ := hu
  refine ⟨C * 2.500012 * 2.007, by positivity, ?_⟩
  filter_upwards [hu] with l hl
  intro τ
  have hbase : (5:ℝ) ^ blockExponent δ = 2.500012 / (2.007:ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2.007)]
    have h5 : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<5)).ne'
    rw [show Real.log 5 * blockExponent δ =
        Real.log 2.500012 - Real.log 2.007 * δ by
          unfold blockExponent; field_simp,
        Real.exp_sub, Real.exp_log (by norm_num)]
  have hb : ((2.007:ℝ)^δ)^l ≤ 2.007^(height (l+1)) * (2.007:ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← pow_succ, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa using hh l
  refine (hl τ).trans ?_
  rw [hbase, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * 2.500012^(l+1) * (2.007^(height (l+1)) * (2.007:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Exact exponent comparison for the smaller fourth-moment calculation. -/
theorem short_exponent_lt : blockExponent (1/40) < 0.55851 := by
  have hint : 2500012^100000 * 1000^2500 < 2007^2500 * 5^55851 * 1000000^100000 := by
    decide +kernel
  unfold blockExponent
  rw [show (2.500012 : ℝ) = 2500012 / 1000000 by norm_num,
      show (2.007 : ℝ) = 2007 / 1000 by norm_num,
      show (0.55851 : ℝ) = 55851 / 100000 by norm_num]
  have cmp : ((2500012 : ℝ) / 1000000) ^ 100000 <
      ((2007 : ℝ) / 1000) ^ 2500 * 5 ^ 55851 := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hint
  have h := Real.log_lt_log (by positivity) cmp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← mul_div_assoc, ← sub_div, div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  linarith only [h]

theorem short_counting_of_blocks (hu : BlockEstimate shortHeight) : CountingBound 0.55851 := by
  have hh (l : ℕ) : 1/40 * (l : ℝ) ≤ (shortHeight (l+1) : ℝ) + 1 := by
    have h : l ≤ 40 * (shortHeight (l+1) + 1) := by unfold shortHeight; omega
    have h' : (l:ℝ) ≤ 40 * ((shortHeight (l+1) : ℝ) + 1) := by exact_mod_cast h
    linarith
  exact counting_of_uniform (blocks_size _) (blocks_uniform hh hu) (by positivity)
    (by norm_num) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) short_exponent_lt)

theorem counting_of_blocks (hu : BlockEstimate fullHeight) : CountingBound 0.55635 := by
  have hh (l : ℕ) : 3/100 * (l : ℝ) ≤ (fullHeight (l+1) : ℝ) + 1 := by
    have h : 3*l ≤ 100 * (fullHeight (l+1) + 1) := by unfold fullHeight; omega
    have h' : 3*(l:ℝ) ≤ 100 * ((fullHeight (l+1) : ℝ) + 1) := by exact_mod_cast h
    linarith
  exact counting_of_uniform (blocks_size _) (blocks_uniform hh hu) (by positivity)
    (by norm_num) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) exponent_lt)

end EvenPowerDigits
