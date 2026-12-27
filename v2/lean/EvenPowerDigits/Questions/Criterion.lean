import EvenPowerDigits.Questions.Arc
import EvenPowerDigits

/-! Conditional implications in Section 9. The two long-block moment
hypotheses are not asserted. Here J = l+1 and N = 5^l. -/

namespace EvenPowerDigits.Questions

open Finset Filter Higher
open scoped Topology Classical

noncomputable section

def suffix (l : ℕ) := range (l+1)
def both := blocks fullHeight
def width (γ : ℝ) (l : ℕ) := ⌈((5:ℝ)^l)^γ⌉₊
def first (γ : ℝ) (l : ℕ) := l+1+width γ l+1
def last (γ : ℝ) (l : ℕ) := l+1+2*width γ l

def Target (S : ℕ → Finset ℕ) (γ : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ l : ℕ in atTop, (tested l (S l) 0).Nonempty →
    moment (first γ l) (last γ l) 2 (tested l (S l) 0) ≤ A / (width γ l : ℝ)^2

def SizeBound (S : ℕ → Finset ℕ) (δ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ l : ℕ in atTop,
    ((tested l (S l) 0).card : ℝ) ≤ B * ((5:ℝ)^l)^δ

def TotalBound (S : ℕ → Finset ℕ) (γ α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop,
    (∑ m ∈ tested l (S l) 0, ‖Z (first γ l) (last γ l) m‖^4) ≤ C * ((5:ℝ)^l)^α

variable {γ δ α : ℝ} {S : ℕ → Finset ℕ}

theorem positions (γ : ℝ) (l : ℕ) :
    first γ l = last γ l - width γ l + 1 ∧ first γ l ≤ last γ l ∧
    last γ l - first γ l + 1 = width γ l := by
  have hp : 0 < width γ l := Nat.ceil_pos.mpr (by positivity)
  unfold first last
  omega

theorem suffix_size : SizeBound suffix 0.570 := by
  obtain ⟨C,hC,h⟩ := suffix_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  rw [power_interchange]
  exact (hl 0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (suffix_rate.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) l)
    hC.le)

theorem both_size : SizeBound both 0.55635 := by
  obtain ⟨⟨_,D,_,hD,h⟩,hr⟩ := two_blocks
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with l hl
  exact (hl 0).2.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hr.le) hD.le)

theorem total_bound (ht : Target S γ) (hs : SizeBound S δ) : TotalBound S γ (δ-2*γ) := by
  obtain ⟨A,hA,h⟩ := ht
  obtain ⟨B,hB,h'⟩ := hs
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [h,h'] with l hl hl'
  by_cases hn : (tested l (S l) 0).Nonempty
  · have hc : (0:ℝ) < (tested l (S l) 0).card := by exact_mod_cast card_pos.mpr hn
    have hh : ((5:ℝ)^l)^γ ≤ (width γ l:ℝ) := Nat.le_ceil _
    have ht := (div_le_iff₀ hc).mp (hl hn)
    refine ht.trans ?_
    have hpow : ((5:ℝ)^l)^(2*γ) = (((5:ℝ)^l)^γ)^2 := by
      rw [mul_comm (2:ℝ),Real.rpow_mul (by positivity),Real.rpow_two]
    rw [Real.rpow_sub (by positivity),hpow]
    calc
      _ ≤ A / (((5:ℝ)^l)^γ)^2 * (B * ((5:ℝ)^l)^δ) := by
        exact mul_le_mul (div_le_div_of_nonneg_left hA.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hh _)) hl' hc.le (by positivity)
      _ = _ := by ring
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity

theorem excludes_windows (ht : TotalBound S γ α) (ha : α < 0) :
    ∀ᶠ l : ℕ in atTop, ∀ m ∈ window l, ¬ admissible (2^m) := by
  obtain ⟨C,hC,h⟩ := ht
  have htend : Tendsto (fun l : ℕ => C * ((5:ℝ)^α)^l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 5) ha)).const_mul C
  filter_upwards [h,htend.eventually (gt_mem_nhds (pow_pos lower_pos 4))] with l hl he
  intro m hm hp
  have hmem : m ∈ tested l (S l) 0 := by
    refine mem_filter.mpr ⟨hm,?_⟩
    simpa using (passes_nat (S l) (2^m)).mpr (fun i _ => hp i)
  rw [power_interchange] at hl
  exact he.not_ge ((contribution hmem hp (positions γ l).2.1).trans hl)

theorem finite_of_total (ht : TotalBound S γ α) (ha : α < 0) :
    Set.Finite {m : ℕ | admissible (2^m)} := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (excludes_windows ht ha)
  apply (Set.finite_Iio (5^k : ℕ)).subset
  intro m hm
  by_contra! h
  have hl : 5^k ≤ m := not_lt.mp h
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hl
  exact hk _ (Nat.le_log_of_pow_le (by decide : 1 < 5) hl) m
    (mem_Ico.mpr ⟨Nat.pow_log_le_self _ hp.ne',Nat.lt_pow_succ_log_self (by decide) _⟩) hm

theorem suffix_criterion (ht : Target suffix 0.29) :
    TotalBound suffix 0.29 (-0.010) ∧ Set.Finite {m : ℕ | admissible (2^m)} := by
  have hh := total_bound ht suffix_size
  rw [show (0.570:ℝ)-2*0.29 = -0.010 by norm_num] at hh
  exact ⟨hh,finite_of_total hh (by norm_num)⟩

theorem both_criterion (ht : Target both 0.279) :
    TotalBound both 0.279 (-0.00165) ∧ Set.Finite {m : ℕ | admissible (2^m)} := by
  have hh := total_bound ht both_size
  rw [show (0.55635:ℝ)-2*0.279 = -0.00165 by norm_num] at hh
  exact ⟨hh,finite_of_total hh (by norm_num)⟩

end
end EvenPowerDigits.Questions
