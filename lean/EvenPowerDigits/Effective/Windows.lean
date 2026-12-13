import EvenPowerDigits.Effective.Classes
import EvenPowerDigits.Effective.Masks

namespace EvenPowerDigits.Effective

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {l : ℕ}

theorem finite_comparison :
    ((2.500012:ℝ)/(5/2))^50000 ≤ 1.3 := by
  have hh : 10*625003^50000 ≤ 13*625000^50000 := by decide +kernel
  rw [show (2.500012:ℝ)/(5/2) = 625003/625000 by norm_num,
    show (1.3:ℝ) = 13/10 by norm_num,div_pow,
    div_le_div_iff₀ (by positivity) (by norm_num),mul_comm]
  exact_mod_cast hh

theorem early (hl : l ≤ 50000) :
    (1.8:ℝ) * 2.500012^(l+1) ≤ 6*(5/2)^l := by
  have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.500012/(5/2)) hl).trans finite_comparison
  rw [div_pow,div_le_iff₀ (by positivity)] at h
  rw [pow_succ]
  linarith only [h,show 0 ≤ (5/2:ℝ)^l by positivity]

theorem late (hl : 50000 ≤ l) :
    (2:ℝ) * (1.8 * 2.500012^(l+1)) ≤ 2.007^(height (l+1)) * (6*(5/2)^l) := by
  let h := height (l+1)
  have he : l ≤ 400*h := by unfold h height;omega
  have hh : 1 ≤ h := by unfold h height;omega
  have h₁ : ((2.500012:ℝ)/(5/2))^l ≤ 1.1^h := by
    refine (pow_le_pow_right₀ (by norm_num) he).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (show (2.500012/ (5/2):ℝ)^400 ≤ 1.1 by
        rw [show (400:ℕ) = 200*2 by decide,pow_mul]
        exact (pow_le_pow_left₀ (by positivity)
          (show (2.500012/(5/2):ℝ)^200 ≤ 1.01 by norm_num) 2).trans (by norm_num)) _
  have h₂ : (1.1:ℝ)^h ≤ 0.55 * 2.007^h := by
    rw [← div_le_iff₀ (by positivity),← div_pow]
    refine (pow_le_pow_of_le_one (by positivity) (by norm_num) hh).trans (by norm_num)
  have ht := h₁.trans h₂
  rw [div_pow,div_le_iff₀ (by positivity)] at ht
  change _ ≤ (2.007:ℝ)^h * _
  rw [pow_succ]
  linarith only [ht,show 0 ≤ (2.007:ℝ)^h*(5/2)^l by positivity]

def positions (l : ℕ) :=
  if l < 50000 then range (l+1) else blocks height l

theorem positions_size (l : ℕ) : (positions l).card ≤ 2*(l+1) := by
  unfold positions
  split
  · rw [card_range];omega
  exact blocks_size height l

theorem uniform_window (hw : ∀ j u, (f j u : ℝ) ≤ 1.8 * 2.500012^j)
    (l : ℕ) (τ : ℤ) :
    ((tested l (positions l) τ).card:ℝ) ≤ 6 * (5/2)^l := by
  have hh := hw (l+1) (-τ)
  rw [f_eq_card,Int.cast_natCast] at hh
  have he := (Nat.cast_le.mpr (tested_le_fiber l τ)).trans hh
  unfold positions
  split
  · rename_i h
    exact he.trans (early h.le)
  rename_i h
  have hl := le_of_not_gt h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2.007:ℝ)^height (l+1))
  exact (per_period hl τ).trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans (late hl))

theorem per_window (hw : ∀ j u, (f j u : ℝ) ≤ 1.8 * 2.500012^j) (l : ℕ) :
    ((good 0 l).card:ℝ) ≤ 6 * (5/2)^l ∧
    ∀ K, ((good K l).card:ℝ) ≤ 48 * ((l:ℝ)+1)^K * (5/2)^l := by
  have hh := shifted_count (uniform_window hw l)
  constructor
  · simpa only [masks,card_singleton,Nat.cast_one,one_mul] using hh 0
  intro K
  have hp : ((positions l).card:ℝ) ≤ 2*((l:ℝ)+1) := by exact_mod_cast positions_size l
  exact (hh K).trans ((mul_le_mul_of_nonneg_right
    (mask_count (by linarith [Nat.cast_nonneg (α := ℝ) l]) hp K)
    (by positivity)).trans_eq (by ring))

theorem sum_bound {K L X : ℕ} (hX : X ≤ 5^(L+1)) {A : ℝ} (hA : 0 ≤ A)
    (hh : ∀ l ≤ L, ((good K l).card:ℝ) ≤ A*(5/2)^l) :
    (powerCount K X:ℝ) ≤ (5/3)*A*(5/2)^L+1 := by
  have hw : (powerCount K X:ℝ) ≤ (∑ l ∈ range (L+1), ((good K l).card:ℝ))+1 := by
    exact_mod_cast sum_windows K X _ hX
  refine hw.trans (add_le_add_left ?_ _)
  refine (sum_le_sum (g := fun l => A*(5/2:ℝ)^l)
    (fun l hl => hh l (Nat.le_of_lt_succ (mem_range.mp hl)))).trans ?_
  rw [← mul_sum,geom_sum_eq (by norm_num : (5/2:ℝ) ≠ 1),pow_succ]
  norm_num
  linarith only [hA]

end
end EvenPowerDigits.Effective
