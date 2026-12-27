import EvenPowerDigits.Norm.Families

/-! E and P are the fourth and supremum norms, respectively. Their
arguments record the residue depth d, the extra depth k (j = d+k),
the number m of intervals, and the input pair i, r. -/

namespace EvenPowerDigits.Norms

open Finset Moment

variable {m d k i : ℕ} {r : ℤ} {t C : ℝ}

noncomputable def E (d k m i : ℕ) (r : ℤ) :=
  sSup {y : ℝ | ∃ t, cell m i t ∧ y = fourth d k r t ^ ((4:ℝ)⁻¹)}

noncomputable def P (d k m i : ℕ) (r : ℤ) :=
  sSup {z : ℝ | ∃ t, cell m i t ∧ ∃ y ∈ range (5^k), z = H (d+k) (liftAt d r y) t}

theorem cell_mem (hi : i < m) : cell m i ((i:ℝ)/m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hi
  rw [cell,mul_div_cancel₀ _ hp.ne']
  simp

theorem E_lower (ht : cell m i t) (d k : ℕ) (r : ℤ) :
    fourth d k r t ^ ((4:ℝ)⁻¹) ≤ E d k m i r := by
  refine le_csSup ?_ ⟨t,ht,rfl⟩
  refine ⟨(5^k * (((6/5:ℝ)^(d+k))^4))^((4:ℝ)⁻¹),?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact Real.rpow_le_rpow (fourth_pos _ _ _ _).le (fourth_upper _ _ _ _) (by norm_num)

theorem E_pos (hi : i < m) (d k : ℕ) (r : ℤ) : 0 < E d k m i r :=
  (Real.rpow_pos_of_pos (fourth_pos _ _ _ _) _).trans_le (E_lower (cell_mem hi) _ _ _)

theorem fourth_le_E (ht : cell m i t) (d k : ℕ) (r : ℤ) :
    fourth d k r t ≤ E d k m i r ^ 4 := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (fourth_pos d k r t).le _)
    (E_lower ht d k r) 4
  rwa [← Real.rpow_mul_natCast (fourth_pos _ _ _ _).le,Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num),Real.rpow_one] at h

theorem E_le (hi : i < m) (hc : 0 ≤ C)
    (h : ∀ t, cell m i t → fourth d k r t ≤ C^4) : E d k m i r ≤ C := by
  refine csSup_le ⟨_,_,cell_mem hi,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  have he := Real.rpow_le_rpow (fourth_pos _ _ _ _).le (h t ht) (by norm_num : (0:ℝ) ≤ 4⁻¹)
  rwa [← Real.rpow_natCast_mul hc,Nat.cast_ofNat,mul_inv_cancel₀ (by norm_num),Real.rpow_one] at he

theorem P_lower (ht : cell m i t) (d k : ℕ) (r : ℤ) (y : ℕ) (hy : y ∈ range (5^k)) :
    H (d+k) (liftAt d r y) t ≤ P d k m i r := by
  refine le_csSup ?_ ⟨t,ht,y,hy,rfl⟩
  refine ⟨(6/5:ℝ)^(d+k),?_⟩
  rintro _ ⟨s,_,z,_,rfl⟩
  exact H_elementary _ _ _

theorem P_pos (hi : i < m) (d k : ℕ) (r : ℤ) : 0 < P d k m i r :=
  (H_pos _ _ _).trans_le (P_lower (cell_mem hi) d k r 0 (mem_range.mpr (by positivity)))

theorem H_le_P (ht : cell m i t) {a : ℤ} (ha : a ≡ r [ZMOD 5^d]) (k : ℕ) :
    H (d+k) a t ≤ P d k m i r := by
  obtain ⟨y,hy,he⟩ := all_lifts d k r a ha
  rw [H_congr he]
  exact P_lower ht d k r y hy

theorem P_le (hi : i < m)
    (h : ∀ t, cell m i t → ∀ y ∈ range (5^k), H (d+k) (liftAt d r y) t ≤ C) :
    P d k m i r ≤ C := by
  refine csSup_le ⟨_,_,cell_mem hi,0,mem_range.mpr (by positivity),rfl⟩ ?_
  rintro _ ⟨t,ht,y,hy,rfl⟩
  exact h t ht y hy

end EvenPowerDigits.Norms
