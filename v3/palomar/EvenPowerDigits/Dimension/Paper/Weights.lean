module

public import EvenPowerDigits.Dimension.Paper.Prefixes

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) (n M q : ℕ)

def localQ (i : Level S.p (S.e*n)) :=
  ∑ x : Level S.p M, S.mass (S.e*n+M) (join i x) ^ q

def prob (i : Level S.p (S.e*n)) :=
  S.mass (S.e*n) i ^ q / S.moment q (S.e*n)

def conditional (i : Level S.p (S.e*n)) (x : Level S.p M) :=
  S.mass (S.e*n+M) (join i x) / S.mass (S.e*n) i

def ratio (i : Level S.p (S.e*n)) :=
  (∑ x, conditional S n M i x ^ q) / S.moment q M

theorem conditional_eq (hM : S.e*n + M = S.separatedDepth*n) (i : Level S.p (S.e*n))
    (x : Level S.p M) :
    conditional S n M i x =
      convolution (shifts S n M i) (tail S n M) x / (shifts S n M i).card := by
  rw [conditional,combined_conv S n M hM,shifts_size S n M hM,div_div]

theorem conditional_total (i : Level S.p (S.e*n)) (hi : 0 < S.mass (S.e*n) i) :
    ∑ x, conditional S n M i x = 1 := by
  unfold conditional
  rw [← sum_div,div_eq_iff hi.ne',one_mul]
  simp_rw [combined_mass]
  rw [← sum_div,sum_comm,inBall_mass]
  have he (w : ℕ) : ∑ x, tail S n M (x-shift S n M w) = 1 :=
    ((Equiv.subRight _).sum_comp (tail S n M)).trans (tail_total S n M)
  simp_rw [he]
  simp

theorem local_nonneg (i : Level S.p (S.e*n)) : 0 ≤ localQ S n M q i :=
  sum_nonneg fun _ _ => pow_nonneg (S.mass_nonneg _ _) _

theorem local_sum :
    ∑ i, localQ S n M q i = S.moment q (S.e*n+M) := by
  simp only [localQ,System.moment,rpow_natCast]
  exact join_sum S n M (fun x => S.mass _ x ^ q)

theorem local_bound (hq : 2 ≤ q) (i : Level S.p (S.e*n)) :
    localQ S n M q i ≤ S.mass (S.e*n) i ^ q * S.moment q M := by
  have he (w : ℕ) : ∑ x, tail S n M (x-shift S n M w)^q = S.moment q M :=
    ((Equiv.subRight _).sum_comp (fun y => tail S n M y ^ q)).trans (tail_moment S n q M)
  unfold localQ
  simp_rw [combined_mass,div_pow]
  rw [← sum_div,inBall_mass,div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (uniform_moment hq _ (fun w x => tail S n M (x-shift S n M w))
      (fun _ _ _ => tail_nonneg S n M _) _ (fun w _ => (he w).le)) (by positivity)

theorem prob_total : ∑ i, prob S n q i = 1 := by
  unfold prob
  rw [← sum_div,div_eq_iff (S.moment_pos _ _).ne',one_mul]
  simp only [System.moment,rpow_natCast]

theorem prob_nonneg (i : Level S.p (S.e*n)) : 0 ≤ prob S n q i :=
  div_nonneg (pow_nonneg (S.mass_nonneg _ _) _) (S.moment_pos _ _).le

theorem ratio_eq (i : Level S.p (S.e*n)) :
    ratio S n M q i = localQ S n M q i / (S.mass (S.e*n) i ^ q * S.moment q M) := by
  simp only [ratio,conditional,localQ,div_pow,← sum_div,div_div]

theorem ratio_bounds (hq : 2 ≤ q) (i : Level S.p (S.e*n)) :
    0 ≤ ratio S n M q i ∧ ratio S n M q i ≤ 1 := by
  rw [ratio_eq]
  have hp := mul_nonneg (pow_nonneg (S.mass_nonneg (S.e*n) i) q) (S.moment_pos q M).le
  exact ⟨div_nonneg (local_nonneg _ _ _ _ _) hp,
    div_le_one_of_le₀ (local_bound S n M q hq i) hp⟩

theorem prob_ratio (hq : 2 ≤ q) (i : Level S.p (S.e*n)) :
    prob S n q i * ratio S n M q i =
      localQ S n M q i / (S.moment q (S.e*n) * S.moment q M) := by
  rw [ratio_eq,prob]
  rcases (S.mass_nonneg (S.e*n) i).eq_or_lt with he|he
  · have hl := local_bound S n M q hq i
    rw [← he,zero_pow (by omega : q ≠ 0),zero_mul] at hl
    simp only [le_antisymm hl (local_nonneg S n M q i),zero_div,mul_zero]
  have h₁ := S.moment_pos q (S.e*n)
  have h₂ := S.moment_pos q M
  field_simp

theorem weighted_sum (hq : 2 ≤ q) :
    ∑ i, prob S n q i * ratio S n M q i =
      S.moment q (S.e*n+M) / (S.moment q (S.e*n)*S.moment q M) := by
  simp_rw [prob_ratio S n M q hq]
  rw [← sum_div,local_sum]

end
end EvenPowerDigits.Dim.Paper
