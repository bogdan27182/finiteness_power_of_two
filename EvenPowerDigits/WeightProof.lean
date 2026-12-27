module

public import EvenPowerDigits.Transfer
public import EvenPowerDigits.WeightTable

@[expose] public section


/-! Soundness of the level-19 certificate, independent of how the weights are found. -/

namespace EvenPowerDigits.Certificate

theorem allRows_spec {f : ℕ → Bool} {k i : ℕ} (h : allRows f k i = true)
    (u : ℕ) (hl : i * 2^k ≤ u) (hr : u < (i+1) * 2^k) : f u = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,mul_one] at hl hr
    rw [show u = i by omega]
    exact h
  | succ k ih =>
    rw [allRows, Bool.and_eq_true] at h
    rw [pow_succ] at hl hr
    by_cases hm : u < (i*2+1)*2^k
    · exact ih h.1 (by linarith) hm
    · exact ih h.2 (le_of_not_gt hm) (by linarith)

def residue (u : ℤ) := (u % 1048576).toNat

theorem residue_congr (u : ℤ) : (residue u : ℤ) = u % 1048576 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem residue_lt (u : ℤ) : residue u < 1048576 := by
  have := residue_congr u
  omega

noncomputable def weight (v : ℕ → ℕ) (u : ℤ) : ℝ := v (residue u % 524288)

/-- Multiplication by 314573 inverts 5 modulo 2^19. Subtract the digit
before halving, with enough padding to avoid truncated subtraction. -/
theorem parent_index {k : ℕ} (hk : k ≥ 19) (u : ℤ)
    (a : ℕ) (ha : a < 5) (hp : 2 ∣ u - a) :
    residue (parent k u a) % 524288 =
      ((residue u / 2 + 524288 - a / 2) * 314573) % 524288 := by
  have h : (1048576:ℤ) ∣ 10 * parent k u a + a - u := by
    exact (show (2:ℤ)^20 ∣ 2^(k+2) from pow_dvd_pow _ (by omega)).trans (parent_spec k hp)
  have hu := residue_congr u
  have hv := residue_congr (parent k u a)
  omega

theorem row_eq (v : ℕ → ℕ) {k : ℕ} (hk : k ≥ 19) (u : ℤ) :
    transfer k (weight v) u = (row v 524288 314573 (residue u) : ℝ) := by
  have he (a : ℕ) (ha : a < 5) (hp : 2 ∣ u - a) :
      weight v (parent k u a) =
      (v (((residue u / 2 + 524288 - a / 2) * 314573) % 524288) : ℝ) := by
    unfold weight
    rw [parent_index hk u a ha hp]
  have hu := residue_congr u
  unfold transfer row
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  by_cases hp : residue u % 2 = 0
  · have h0 := he 0 (by decide) (by omega)
    have h2 := he 2 (by decide) (by omega)
    have h4 := he 4 (by decide) (by omega)
    norm_num only at h0 h2 h4 ⊢
    simp only [if_pos hp, if_pos (show 2 ∣ u - (0:ℤ) by omega),
      if_neg (show ¬2 ∣ u - (1:ℤ) by omega),
      if_pos (show 2 ∣ u - (2:ℤ) by omega), if_neg (show ¬2 ∣ u - (3:ℤ) by omega),
      if_pos (show 2 ∣ u - (4:ℤ) by omega), h0, h2, h4]
    push_cast
    ring
  · have h1 := he 1 (by decide) (by omega)
    have h3 := he 3 (by decide) (by omega)
    norm_num only at h1 h3 ⊢
    simp only [if_neg hp, if_neg (show ¬2 ∣ u - (0:ℤ) by omega),
      if_pos (show 2 ∣ u - (1:ℤ) by omega), if_neg (show ¬2 ∣ u - (2:ℤ) by omega),
      if_pos (show 2 ∣ u - (3:ℤ) by omega), if_neg (show ¬2 ∣ u - (4:ℤ) by omega), h1, h3]
    push_cast
    ring


/-- Soundness of the four integer comparisons, simultaneously for every lift. -/
theorem transfer_bounds {v : ℕ → ℕ}
    (hc : allRows (test v 524288 314573 2499988 2500012 1000000) 20 0 = true)
    (k : ℕ) (hk : k ≥ 19) (u : ℤ) :
    1 ≤ weight v u ∧ weight v u ≤ 4294967296 ∧
    2.499988 * weight v u ≤ transfer k (weight v) u ∧
    transfer k (weight v) u ≤ 2.500012 * weight v u := by
  have hh := allRows_spec hc (residue u) (by simp) (residue_lt u)
  simp only [test, Bool.and_eq_true, Nat.ble_eq] at hh
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hh
  rw [row_eq v hk]
  unfold weight
  have h3' : (2499988:ℝ) * v (residue u % 524288) ≤
      1000000 * (row v 524288 314573 (residue u) : ℝ) := by exact_mod_cast h3
  have h4' : 1000000 * (row v 524288 314573 (residue u) : ℝ) ≤
      2500012 * (v (residue u % 524288) : ℝ) := by exact_mod_cast h4
  exact ⟨by exact_mod_cast h1, by exact_mod_cast (show v _ ≤ 4294967296 from h2),
    by linarith only [h3'], by linarith only [h4']⟩

/-- Upper and lower word counts for arbitrary lengths, including length zero. -/
theorem uniform_words_of_check {v : ℕ → ℕ}
    (hc : allRows (test v 524288 314573 2499988 2500012 1000000) 20 0 = true)
    (j : ℕ) (u : ℤ) :
    (1 / 4294967296 : ℝ) * 2.499988^j ≤ (f j u : ℝ) ∧
    (f j u : ℝ) ≤ 4294967296 * 2.500012^j := by
  have hb := transfer_bounds hc
  constructor
  · let W := fun x => weight v x * (1 / 4294967296)
    have hmax (x) : W x ≤ 1 := by
      unfold W
      linarith only [(hb 19 le_rfl x).2.1]
    have hstep (k) (hk : k ≥ 19) (x) :
        2.499988 * W x ≤ transfer k W x := by
      unfold W
      rw [transfer_mul]
      linarith only [(hb k hk x).2.2.1]
    refine le_trans ?_ (f_lower (by norm_num) hmax hstep j u)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold W
    linarith only [(hb 19 le_rfl u).1]
  · have h := f_upper (t := 19) (V := weight v) (r := 2.500012) (by norm_num)
      (fun x => (hb 19 le_rfl x).1) (fun k hk x => (hb k hk x).2.2.2) j u
    exact h.trans (mul_le_mul_of_nonneg_right (hb 19 le_rfl u).2.1 (by positivity))

end EvenPowerDigits.Certificate
