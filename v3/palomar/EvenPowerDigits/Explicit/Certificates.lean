module

public import EvenPowerDigits.Explicit.Rows

@[expose] public section


/-! Interpretation of the comparison and attainment tests. -/

namespace EvenPowerDigits.Explicit

noncomputable def L : ℝ := 577622413095564 / 231048964824564
noncomputable def C : ℝ := 364807976076022 / 212729121707205

theorem certified {v : Array ℕ} (h : checkVector v = true) (k : ℕ) (hk : k ≥ 30) (u : ℤ) :
    212729121707205 ≤ weight 30 v u ∧ weight 30 v u ≤ 364807976076022 ∧
    transfer k (weight 30 v) u ≤ L * weight 30 v u := by
  simp only [checkVector, Bool.and_eq_true, sweep_iff, Nat.ble_eq] at h
  have hr := res_lt (30+1) u
  rw [pow_succ'] at hr
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h.1.1.1 _ hr
  rw [row_eq _ hk]
  unfold weight L
  rw [res_succ]
  refine ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h₃

theorem extrema {v : Array ℕ} (h : checkVector v = true) :
    (∃ i : ℤ, weight 30 v i = 212729121707205) ∧
    (∃ i : ℤ, weight 30 v i = 364807976076022) ∧
    ∃ i : ℤ, ∀ k ≥ 30, transfer k (weight 30 v) i = L * weight 30 v i := by
  simp only [checkVector, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    sweep_iff, bne_iff_ne] at h
  obtain ⟨⟨⟨_,h₁⟩,h₂⟩,h₃⟩ := h
  push Not at h₁ h₂ h₃
  obtain ⟨i,hi,hu⟩ := h₁
  obtain ⟨j,hj,hv⟩ := h₂
  obtain ⟨u,hl,hw⟩ := h₃
  refine ⟨⟨i,?_⟩, ⟨j,?_⟩, u, fun k hk => ?_⟩
  · rw [weight,res_nat,Nat.mod_eq_of_lt hi,hu]; norm_num
  · rw [weight,res_nat,Nat.mod_eq_of_lt hj,hv]; norm_num
  · rw [row_eq _ hk, weight, res_nat, res_nat, pow_succ' _ 30, Nat.mod_eq_of_lt hl, L,
      div_mul_eq_mul_div, eq_div_iff (by norm_num), mul_comm]
    exact_mod_cast hw

/-- The transfer bound only needs the inequalities, independent of how the
vector was generated and where its extreme values are attained. -/
theorem word_bound {v : Array ℕ} (h : checkVector v = true) (j : ℕ) (u : ℤ) :
    (f j u : ℝ) ≤ C * L^j := by
  let V := fun i => weight 30 v i * (1 / 212729121707205)
  have hlo (i) : 1 ≤ V i := by unfold V; linarith only [(certified h 30 le_rfl i).1]
  have hhi (i) : V i ≤ C := by unfold V C; linarith only [(certified h 30 le_rfl i).2.1]
  have hs (k : ℕ) (hk : k ≥ 30) (i : ℤ) : transfer k V i ≤ L * V i := by
    unfold V
    rw [transfer_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (certified h k hk i).2.2 (by norm_num)
  have hl : 0 < L := by norm_num [L]
  exact (f_upper hl.le hlo hs j u).trans (mul_le_mul_of_nonneg_right (hhi _) (by positivity))

theorem discrepancy_eq (t : ℕ) (u : ℤ) :
    (discrepancy (counts t) (2^t) (inverse (2^t)) (res (t+1) u) : ℝ) =
    |2 * (f (t+1) u : ℝ) - 5 * (f t u : ℝ)| := by
  rw [transfer_f t t le_rfl, show (fun v => (f t v : ℝ)) = weight t (counts t)
    from funext (counts_eq t), row_eq _ (le_refl t), counts_eq t u, weight, res_succ t]
  simp only [discrepancy]
  generalize row _ _ _ _ = x
  generalize entry _ _ = y
  rcases le_total (2*x) (5*y) with hl | hl
  · rw [Nat.sub_eq_zero_of_le hl, zero_add, Nat.cast_sub hl, abs_of_nonpos]
    · push_cast; ring
    · exact sub_nonpos.mpr (by exact_mod_cast hl)
  · rw [Nat.sub_eq_zero_of_le hl, add_zero, Nat.cast_sub hl, abs_of_nonneg]
    · push_cast; rfl
    · exact sub_nonneg.mpr (by exact_mod_cast hl)

theorem imbalance {t p q : ℕ} (hq : 0 < q) (h : imbalanceCheck t p q = true) :
    (∀ u : ℤ, 0 < (f t u : ℝ) ∧
      |2 * (f (t+1) u : ℝ) / f t u - 5| ≤ p / (q:ℝ)) ∧
    ∃ u : ℤ, |2 * (f (t+1) u : ℝ) / f t u - 5| = p / (q:ℝ) := by
  simp only [imbalanceCheck, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    sweep_iff, bne_iff_ne, decide_eq_true_eq, Nat.ble_eq] at h
  have hl (u : ℤ) : res (t+1) u < 2 * 2^t := by rw [← pow_succ']; exact res_lt _ _
  have hp (u : ℤ) : 0 < (f t u : ℝ) := by
    rw [counts_eq,weight,res_succ]
    exact_mod_cast (h.1 _ (hl u)).1
  have he (u : ℤ) : |2 * (f (t+1) u : ℝ) / f t u - 5| =
      (discrepancy (counts t) (2^t) (inverse (2^t)) (res (t+1) u) : ℝ) / f t u := by
    rw [discrepancy_eq, div_sub' (hp u).ne', mul_comm (↑(f t u) : ℝ) 5, abs_div, abs_of_pos (hp u)]
  constructor
  · intro u
    refine ⟨hp u, ?_⟩
    rw [he, div_le_div_iff₀ (hp u) (by positivity), mul_comm, counts_eq, weight, res_succ t]
    exact_mod_cast (h.1 _ (hl u)).2
  · have hm := h.2
    push Not at hm
    obtain ⟨i,hi,hi'⟩ := hm
    refine ⟨i, ?_⟩
    rw [he, div_eq_div_iff (hp i).ne' (by positivity), mul_comm, counts_eq, weight,
      res_nat, res_nat, pow_succ', Nat.mod_eq_of_lt hi]
    exact_mod_cast hi'

end EvenPowerDigits.Explicit
