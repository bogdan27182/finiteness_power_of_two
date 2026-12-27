import EvenPowerDigits.Dimension.Noda
import EvenPowerDigits.Explicit.Weighted

namespace EvenPowerDigits.Noda

noncomputable section

open Finset Filter Real
open scoped Topology Classical

/-!
The weighted formulation in the paragraph before Corollary 5.2.
Each factor includes any prescribed leading zeros. The parity bound
and the proposed bound for digit indicators are distinguished here.
-/

def productWeight (h : ℕ → ℝ) (n w : ℕ) := ∏ i ∈ range n, h (digit w i)

def weightedSum (h : ℕ → ℝ) (n : ℕ) := ∑ w ∈ Ω n, productWeight h n w

def weightedΨ (h : ℕ → ℝ) (n : ℕ) : EReal :=
  ((1/(n:ℝ):ℝ):EReal) * ENNReal.log (ENNReal.ofReal (weightedSum h n / (Ω n).card))

def E (h : ℕ → ℝ) := ∑ a ∈ range 10, if 2 ∣ a then h a else 0
def O (h : ℕ → ℝ) := ∑ a ∈ range 10, if 2 ∣ a then 0 else h a

def classWeight (h : ℕ → ℝ) (n : ℕ) (u : ℤ) :=
  ∑ w ∈ range (10^n), if (2:ℤ)^n ∣ (w:ℤ)-u then productWeight h n w else 0

variable {h : ℕ → ℝ} {a n : ℕ}

theorem parity_sum (h : ℕ → ℝ) : E h + O h = ∑ a ∈ range 10, h a := by
  rw [E,O,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem parity_cap (h : ℕ → ℝ) (u : ℤ) :
    (∑ a ∈ range 10, if 2 ∣ u - a then h a else 0) ≤ max (E h) (O h) := by
  by_cases hu : 2 ∣ u
  · refine le_trans (b := E h) (le_of_eq ?_) (le_max_left _ _)
    apply sum_congr rfl
    intro a _
    split_ifs <;> first | rfl | omega
  refine le_trans (b := O h) (le_of_eq ?_) (le_max_right _ _)
  apply sum_congr rfl
  intro a _
  split_ifs <;> first | rfl | omega

theorem product_step (h : ℕ → ℝ) (n x : ℕ) (ha : a < 10) :
    productWeight h (n+1) (10*x+a) = h a * productWeight h n x := by
  rw [productWeight,prod_range_succ',productWeight,mul_comm]
  have hd : digit (10*x+a) 0 = a := by simp [digit,Nat.mod_eq_of_lt ha]
  rw [hd]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div (by decide : 0 < 10),
    Nat.div_eq_of_lt ha,add_zero,digit]

theorem class_step (h : ℕ → ℝ) (n : ℕ) (u : ℤ) :
    classWeight h (n+1) u = ∑ a ∈ range 10, if 2 ∣ u-a then
      h a * classWeight h n (parent n u a) else 0 := by
  rw [classWeight,Explicit.digits_sum]
  apply sum_congr rfl
  intro a ha
  by_cases hp : 2 ∣ u-(a:ℤ)
  · rw [if_pos hp,classWeight,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Explicit.divisible_iff le_rfl x hp,product_step h n x (mem_range.mp ha)]
    split <;> simp
  rw [if_neg hp]
  apply sum_eq_zero
  intro x _
  refine if_neg fun hd => hp ?_
  have := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hd
  omega

theorem class_bound (hh : ∀ a < 10, 0 ≤ h a) (n : ℕ) (u : ℤ) :
    classWeight h n u ≤ (max (E h) (O h))^n := by
  have hp : 0 ≤ max (E h) (O h) := by
    refine le_trans ?_ (le_max_left _ _)
    unfold E
    apply sum_nonneg
    intro a ha
    split
    · exact hh _ (mem_range.mp ha)
    exact le_rfl
  induction n generalizing u with
  | zero => simp [classWeight,productWeight]
  | succ n ih =>
    rw [class_step,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (parity_cap h u) (pow_nonneg hp n))
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    split
    · exact mul_le_mul_of_nonneg_left (ih _) (hh _ (mem_range.mp ha))
    simp

theorem weight_nonneg (hh : ∀ a < 10, 0 ≤ h a) (n w : ℕ) :
    0 ≤ productWeight h n w :=
  prod_nonneg fun _ _ => hh _ (Nat.mod_lt _ (by decide))

theorem weighted_sum_le (hh : ∀ a < 10, 0 ≤ h a) (hn : 0 < n) :
    0 ≤ weightedSum h n ∧ weightedSum h n ≤ (max (E h) (O h))^n := by
  refine ⟨sum_nonneg fun _ _ => weight_nonneg hh _ _,le_trans ?_ (class_bound hh n 0)⟩
  let f := fun w : ℕ => if (2:ℤ)^n ∣ (w:ℤ)-0 then productWeight h n w else 0
  have he : weightedSum h n = ∑ w ∈ Ω n, f w := by
    refine sum_congr rfl fun w hw => ?_
    have hw' : 2^n ∣ w := ((mem_Ω hn).mp hw).2.1
    have hc : (2:ℤ)^n ∣ (w:ℤ) := by exact_mod_cast hw'
    simp [f,hc]
  rw [he]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro w _ _
  unfold f
  split
  · exact weight_nonneg hh _ _
  exact le_rfl

theorem weighted_limsup (hh : ∀ a < 10, 0 ≤ h a) (hp : ∃ a < 10, 0 < h a) :
    limsup (weightedΨ h) atTop ≤ ENNReal.log (ENNReal.ofReal (max (E h) (O h) / 5)) := by
  obtain ⟨a,ha,hpos⟩ := hp
  have hs : 0 < E h + O h := by
    rw [parity_sum]
    exact lt_of_lt_of_le hpos (single_le_sum (f := h) (fun j hj => hh _ (mem_range.mp hj))
      (mem_range.mpr ha))
  have hm : 0 < max (E h) (O h) := by
    have := le_max_left (E h) (O h)
    have := le_max_right (E h) (O h)
    linarith
  rw [ENNReal.log_ofReal_of_pos (by positivity)]
  have hz : Tendsto (fun n : ℕ => log (4/5)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := EReal.tendsto_coe.mpr (hz.const_sub (log (max (E h) (O h) / 5)))
  refine (limsup_le_limsup (v := fun n : ℕ =>
    ((log (max (E h) (O h)/5) - log (4/5)/n:ℝ):EReal)) ?_).trans_eq
      (ht.limsup_eq.trans (by rw [sub_zero]))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨h0,h1⟩ := weighted_sum_le hh hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases h0.eq_or_lt with h0|h0
  · rw [weightedΨ,← h0,zero_div,ENNReal.ofReal_zero,ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (by positivity)]
    exact bot_le
  have hc : 0 < ((Ω n).card:ℝ) := by rw [Ω_size hn]; positivity
  rw [weightedΨ,ENNReal.log_ofReal_of_pos (div_pos h0 hc),← EReal.coe_mul,EReal.coe_le_coe_iff,
    log_div h0.ne' hc.ne',Ω_size hn,log_mul (by norm_num) (by positivity),log_pow,
    log_div hm.ne' (by norm_num)]
  have hl := log_le_log h0 h1
  rw [log_pow] at hl
  field_simp
  linarith

def ind (D : Finset ℕ) (d : ℕ) : ℝ := if d ∈ D then 1 else 0

/-- Corollary 5.2 in the weighted formulation. -/
theorem proposed_indicator (D : Finset ℕ) (hD : D ⊆ range 10) :
    limsup (weightedΨ (ind D)) atTop ≤
      ENNReal.log (ENNReal.ofReal ((E (ind D)+O (ind D))/10)) := by
  have he : E (ind D)+O (ind D) = (D.card:ℝ) := by
    rw [parity_sum]
    unfold ind
    rw [sum_boole]
    have hd : (range 10).filter (· ∈ D) = D := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi => hD hi)
    rw [hd]
  rw [he]
  exact indicator_limsup D hD

end
end EvenPowerDigits.Noda
