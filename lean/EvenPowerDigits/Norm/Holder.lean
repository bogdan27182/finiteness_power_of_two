import EvenPowerDigits.Norm.Three

namespace EvenPowerDigits.Norms

open Finset Moment

noncomputable def Hmax (n : ℕ) (t : ℝ) :=
  (range (5^n)).sup' (nonempty_range_iff.mpr (by positivity)) fun x => H n x t

theorem H_le_Hmax (n : ℕ) (b : ℤ) (t : ℝ) : H n b t ≤ Hmax n t := by
  let a := fun _ : ℕ => b
  rw [H_congr (bucket_congr a n 0)]
  exact le_sup' (fun y : ℕ => H n y t) (mem_range.mpr (bucket_lt a n 0))

theorem Hmax_pos (n : ℕ) (t : ℝ) : 0 < Hmax n t := (H_pos n 0 t).trans_le (H_le_Hmax _ _ _)

theorem Hsum (r n k : ℕ) (V A B : ℤ) (hk : k ≤ r) :
    ‖quadratic (r+(n+k)) (r+k) V A B‖ ≤ (5/2)^(n+k) *
      ∑ x ∈ fiber r V, H (n+k) (linFreq r n k A B x) 0 := by
  obtain ⟨U,h⟩ := quadratic_le_linear hk n V A B
  rw [mul_sum]
  exact h.trans (sum_le_sum (fun x _ => linear_le_H _ _ _ _))

theorem holder (r n k : ℕ) (V A B : ℤ) (hk : k ≤ r) (hr : r ≤ k+1) (hA : ¬5 ∣ A) :
    ∑ x ∈ fiber r V, H (n+k) (linFreq r n k A B x) 0 ≤
      (3:ℝ)^(1/4:ℝ)*(f r V:ℝ)^(3/4:ℝ)*Hmax n 0*H₄ k := by
  let F := linFreq r n k A B
  let b := (2:ℤ)^(n+k) * (2^r * B)
  have hc := family_coset n (fiber r V) F b 0 ⟨le_rfl,zero_le_one⟩
    (at_most_three hk hr n V A B hA) (fun x _ => linFreq_coset r n k A B x)
  have h₀ := H₄_pos k
  have h₁ := Hmax_pos n 0
  have hh := pow_le_pow_left₀ (H_pos _ _ _).le (H_le_Hmax n b 0) 4
  have he := (holder_four (fiber r V) (fun x => H (n+k) (F x) 0)).trans
    (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
      (by positivity))
  rw [f_eq_card,Int.cast_natCast]
  apply (pow_le_pow_iff_left₀ (sum_nonneg (fun _ _ => (H_pos _ _ _).le))
    (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ ((fiber r V).card:ℝ))]
  norm_num at he ⊢
  unfold F at he
  linarith only [he]

theorem quadratic_holder (r n k : ℕ) (V A B : ℤ) (hk : k ≤ r) (hr : r ≤ k+1) (hA : ¬5 ∣ A) :
    ‖quadratic (r+(n+k)) (r+k) V A B‖ ≤
      (5/2)^(n+k) * ((3:ℝ)^(1/4:ℝ)*(f r V:ℝ)^(3/4:ℝ)*Hmax n 0*H₄ k) :=
  (Hsum r n k V A B hk).trans
    (mul_le_mul_of_nonneg_left (holder r n k V A B hk hr hA) (by positivity))

end EvenPowerDigits.Norms
