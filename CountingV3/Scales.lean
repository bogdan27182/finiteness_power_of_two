module

public import CountingV3.Logs

@[expose] public section


/-! The two floors, the main term of the transfer estimate and the Markov loss. -/
namespace CountingV3
noncomputable section
open Real

def L (p X : ℝ) : ℕ := ⌊logb 5 X / (2*p-1)⌋₊
def t (p X : ℝ) : ℕ := ⌊p * (L p X : ℝ)⌋₊
def R (p : ℝ) := (2.500001:ℝ)^(2*p) / 5
def mainTerm (p X : ℝ) := (2.500001:ℝ)^(2*t p X) / 5^L p X
def q : ℝ := 80/59

theorem logR (p : ℝ) : log (R p) = 2*p*log 2.500001 - log 5 := by
  rw [R, log_div (by positivity) (by norm_num), log_rpow (by norm_num)]

theorem posR (p : ℝ) : 0 < R p := by unfold R; positivity

theorem exponent_individual : log (R 3.82255) < (2*3.82255-1)*0.504512581*log 5 := by
  rw [logR]
  linarith only [log5000000.1,log2500001.2]

theorem exponent_most : log (R 3.3126) < (2*3.3126-1)*0.492761736*log 5 := by
  rw [logR]
  linarith only [log5000000.1,log2500001.2]

theorem length_le {p X : ℝ} (hp : 3 ≤ p) (hX : 1 ≤ X) :
    (L p X : ℝ) * ((2*p-1)*log 5) ≤ log X := by
  have hx := log_nonneg hX
  have hf := log_pos (by norm_num : (1:ℝ) < 5)
  have he : 0 < 2*p-1 := by linarith
  unfold L logb
  rw [← mul_assoc, ← le_div_iff₀ hf, ← le_div_iff₀ he]
  exact Nat.floor_le (by positivity)

theorem block_le {p : ℝ} (hp : 3 ≤ p) (X : ℝ) : (t p X : ℝ) ≤ p*L p X :=
  Nat.floor_le (mul_nonneg (by linarith) (by positivity))

theorem log_mass {p : ℝ} (hp : 3 ≤ p) (X : ℝ) :
    mainTerm p X ≤ R p ^ L p X := by
  apply (log_le_log_iff (by unfold mainTerm; positivity) (pow_pos (posR p) _)).mp
  rw [mainTerm,log_div (by positivity) (by positivity),log_pow,log_pow,log_pow,logR]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (block_le hp X) (log_pos
    (by norm_num : (1:ℝ) < 2.500001)).le]

theorem R_le {p e X : ℝ} (hp : 3 ≤ p) (he : 0 ≤ e)
    (h : log (R p) < (2*p-1)*e*log 5) (hX : 1 ≤ X) :
    R p ^ L p X ≤ X^e := by
  have hx : 0 < X := by linarith
  apply (log_le_log_iff (pow_pos (posR p) _) (by positivity)).mp
  rw [log_pow,log_rpow hx]
  linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) (L p X)),
    mul_le_mul_of_nonneg_left (length_le hp hX) he]

theorem block_cost {p : ℝ} (hp : 3 ≤ p) (hp' : p ≤ 4) (X : ℝ) :
    (t p X : ℝ) ≤ 4 * R p ^ L p X := by
  have h : 2 ≤ R p := by
    have h₀ := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2.500001 by norm_num)
      (show ((6:ℕ):ℝ) ≤ 2*p by push_cast; linarith)
    rw [rpow_natCast] at h₀
    rw [R,le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
    exact le_trans (by norm_num) h₀
  have hL : (L p X : ℝ) ≤ (2:ℝ)^L p X := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := L p X)).le
  exact (block_le hp X).trans (mul_le_mul hp'
    (hL.trans (pow_le_pow_left₀ (by norm_num) h _)) (by positivity) (by norm_num))

/-- The factor 0.99993 applies to the exceptional *proportion* after
raising to the power 80/59. No floor error is needed at this threshold. -/
theorem exception_rate (X : ℝ) :
    ((3.84476:ℝ) ^ t 3.3126 X) ^ q ≤
      (0.99993:ℝ) ^ L 3.3126 X * (R 3.3126 ^ L 3.3126 X) ^ q := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (0.99993:ℝ)⁻¹)
  rw [log_inv] at h
  have hbase : q * (3.3126 * log 3.84476) ≤ log 0.99993 + q * log (R 3.3126) := by
    rw [logR,q]
    linarith only [h,log3844760.2,log2500001.1,log5000000.2]
  have hr := posR 3.3126
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_rpow (by positivity),log_pow,log_pow,log_pow]
  have hb := mul_le_mul_of_nonneg_right (block_le (by norm_num : (3:ℝ) ≤ 3.3126) X)
      (log_pos (by norm_num : (1:ℝ) < 3.84476)).le
  linarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) (L 3.3126 X)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ q by norm_num [q])]

end
end CountingV3
