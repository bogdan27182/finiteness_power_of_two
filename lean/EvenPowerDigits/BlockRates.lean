import EvenPowerDigits.Decay

/-! The two-block result with the powers of N as stated in Theorem 1.2.
Here J = l+1 and N = 5^l. -/

namespace EvenPowerDigits

open Finset Filter

theorem lower_rate : (5:ℝ)^(0.56932:ℝ) ≤ 2.499988 := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (25000:ℕ) ≠ 0 by decide)).mp ?_
  rw [← Real.rpow_mul_natCast (by norm_num),
    show (0.56932:ℝ)*(25000:ℕ) = ((14233:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, show (2.499988:ℝ) = 2499988/1000000 by norm_num,
    div_pow, le_div_iff₀ (by positivity)]
  have he : 5^14233 * 1000000^25000 ≤ (2499988:ℕ)^25000 := by decide +kernel
  exact_mod_cast he

theorem saving_rate : (5:ℝ)^(0.01298:ℝ) ≤ (2.007:ℝ)^(3/100:ℝ) := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (50000:ℕ) ≠ 0 by decide)).mp ?_
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    show (0.01298:ℝ)*(50000:ℕ) = ((649:ℕ):ℝ) by norm_num,
    show (3/100:ℝ)*(50000:ℕ) = ((1500:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    show (2.007:ℝ) = 2007/1000 by norm_num, div_pow, le_div_iff₀ (by positivity)]
  have he : 5^649 * 1000^1500 ≤ (2007:ℕ)^1500 := by decide +kernel
  exact_mod_cast he

theorem full_height_loss (l : ℕ) : 3/100 * (l:ℝ) ≤ (fullHeight (l+1):ℝ) + 1 := by
  have h : 3*l ≤ 100 * (fullHeight (l+1) + 1) := by unfold fullHeight; omega
  have h' : 3*(l:ℝ) ≤ 100 * ((fullHeight (l+1) : ℝ) + 1) := by exact_mod_cast h
  linarith

theorem power_interchange (l : ℕ) (e : ℝ) : ((5:ℝ)^l)^e = ((5:ℝ)^e)^l := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

theorem full_saving_rate (l : ℕ) :
    1 / (2.007:ℝ)^fullHeight (l+1) ≤ 2.007 * ((5:ℝ)^l)^(-0.01298:ℝ) := by
  have h := pow_le_pow_left₀ (by positivity) saving_rate l
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, power_interchange,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine h.trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num), ← pow_succ', ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using full_height_loss l)

/-- Uniform constants in all three estimates and a common starting scale. -/
def TwoBlockBounds : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ,
    let N := (5:ℝ)^l
    (1/4294967296:ℝ) * N^(0.56932:ℝ) ≤ ((tested l (range (l+1)) τ).card:ℝ) ∧
    ((tested l (blocks fullHeight l) τ).card:ℝ) ≤ D * N^blockExponent (3/100) ∧
    ∀ a < classModulus l, (lowerClass l τ a).Nonempty →
      ((bothClass fullHeight l τ a).card:ℝ) / (lowerClass l τ a).card ≤
        C * (1 / (2.007:ℝ)^fullHeight (l+1)) ∧
      C * (1 / (2.007:ℝ)^fullHeight (l+1)) ≤ C * 2.007 * N^(-0.01298:ℝ)

theorem two_blocks_of_saving
    (hlo : ∀ l τ, (1/4294967296:ℝ)*2.499988^l ≤ ((tested l (range (l+1)) τ).card:ℝ))
    (hu : UniformEstimate (fun l => range (l+1)) 2.500012)
    (hs : ClassSaving fullHeight) : TwoBlockBounds := by
  obtain ⟨D,hD,h₂⟩ := blocks_uniform full_height_loss (blocks_of_saving hu hs)
  obtain ⟨C,hC,h₁⟩ := hs
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h₁,h₂] with l hl hl'
  intro τ N
  refine ⟨?_,?_,?_⟩
  · unfold N
    rw [power_interchange]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lower_rate l)
      (by norm_num)).trans (hlo l τ)
  · unfold N
    rw [power_interchange]
    exact hl' τ
  · intro a ha hne
    have hc : 0 < ((lowerClass l τ a).card:ℝ) := by exact_mod_cast card_pos.mpr hne
    constructor
    · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hc (by positivity), mul_comm]
      exact hl τ a ha
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (full_saving_rate l) hC.le

end EvenPowerDigits
