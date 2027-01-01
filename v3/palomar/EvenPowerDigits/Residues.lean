module

public import EvenPowerDigits.Explicit.Rows

@[expose] public section


/-! Counting identities for words and their residue classes. -/

namespace EvenPowerDigits

open Finset

theorem words_card (j : ℕ) : (words j).card = 5^j := by
  have he (k : ℕ) : wordSum k (fun _ => 1) = (5:ℤ)^k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [wordSum,ih,pow_succ']
  have h := he j
  rw [wordSum_eq] at h
  simp at h
  exact_mod_cast h

theorem sum_f (j : ℕ) : (∑ u ∈ range (2^j), f j u) = (5:ℤ)^j := by
  have hm : ∀ w ∈ words j, w % 2^j ∈ range (2^j) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have he (u : ℕ) (hu : u ∈ range (2^j)) :
      fiber j u = (words j).filter fun w => w%2^j = u := by
    ext w
    simp only [fiber,mem_filter]
    refine and_congr_right fun _ => ?_
    have heq : (2:ℤ)^j ∣ (w:ℤ)-u ↔ w ≡ u [MOD 2^j] := by
      rw [← Int.modEq_iff_dvd,← Int.natCast_modEq_iff]
      push_cast
      exact ⟨Int.ModEq.symm,Int.ModEq.symm⟩
    rw [heq,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hu)]
  calc
    _ = ↑(∑ u ∈ range (2^j), ((words j).filter fun w => w%2^j = u).card) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun u hu => by rw [f_eq_card,he u hu]
    _ = _ := by rw [← card_eq_sum_card_fiberwise hm,words_card]; norm_cast

/-- Count at resolution 2^(t+1) without adding a digit. -/
def refined (t : ℕ) (u : ℤ) := ((words t).filter fun x : ℕ =>
  (2:ℤ)^(t+1) ∣ (x:ℤ)-u).card

theorem D_refined (t : ℕ) (u : ℤ) :
    D t u = (refined t u : ℤ) - refined t (u+2^t) := by
  rw [D,wordSum_eq,sum_sub_distrib]
  simp [hit,refined,sub_add_eq_sub_sub]

theorem f_refined (t : ℕ) (u : ℤ) :
    f t u = (refined t u : ℤ) + refined t (u+2^t) := by
  have h (x n : ℤ) (hn : n ≠ 0) : hit n x = hit (2*n) x + hit (2*n) (x-n) := by
    by_cases h : n ∣ x
    · obtain ⟨q,rfl⟩ := h
      rw [show n*q-n=n*(q-1) by ring,mul_comm 2 n]
      simp only [hit,dvd_mul_right,if_true,mul_dvd_mul_iff_left hn]
      split_ifs <;> omega
    · have h1 : ¬2*n ∣ x := fun v => h ((dvd_mul_left n 2).trans v)
      have h2 : ¬2*n ∣ x-n := fun v => h (by
        simpa using dvd_add ((dvd_mul_left n 2).trans v) (dvd_refl n))
      simp [hit,h,h1,h2]
  rw [f,wordSum_eq]
  simp_rw [fun x => h x (2^t) (by positivity)]
  rw [sum_add_distrib,← pow_succ']
  simp [hit,refined,sub_add_eq_sub_sub]

theorem refined_counts (t : ℕ) (u : ℤ) :
    f (t+1) u = 3*(refined t u : ℤ) + 2*refined t (u+2^t) ∧
    2*f (t+1) u = 5*f t u + D t u :=
  ⟨by linarith only [f_refined t u,D_refined t u,lift_count t u],lift_count _ _⟩

/-- If a positive weight between low and high is a simultaneous
sub- and supersolution, its actual endpoint ratios give both constants. -/
theorem uniform_ratio {t : ℕ} {V : ℤ → ℝ} {a b low high : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : 0 < low) (hhi : 0 < high)
    (hV : ∀ u, low ≤ V u ∧ V u ≤ high)
    (hT : ∀ k ≥ t, ∀ u, a * V u ≤ transfer k V u ∧ transfer k V u ≤ b * V u)
    (j : ℕ) (u : ℤ) :
    low/high * a^j ≤ (f j u : ℝ) ∧ (f j u : ℝ) ≤ high/low * b^j := by
  constructor
  · have hs (k : ℕ) (hk : k ≥ t) (v) :
        a * (V v * (1/high)) ≤ transfer k (fun i => V i * (1/high)) v := by
      rw [transfer_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT k hk v).1 (by positivity)
    have hm (i) : V i * (1/high) ≤ 1 := by
      rw [← mul_div_assoc,mul_one,div_le_one hhi]
      exact (hV i).2
    refine le_trans ?_ (f_lower ha hm hs j u)
    rw [← mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hV u).1 hhi.le)
      (by positivity)
  have hs (k : ℕ) (hk : k ≥ t) (v) :
      transfer k (fun i => V i * (1/low)) v ≤ b * (V v * (1/low)) := by
    rw [transfer_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hT k hk v).2 (by positivity)
  have hm (i) : 1 ≤ V i * (1/low) := by
    rw [← mul_div_assoc,mul_one,one_le_div hlo]
    exact (hV i).1
  refine (f_upper hb hm hs j u).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hV u).2 hlo.le)
    (by positivity)

end EvenPowerDigits
