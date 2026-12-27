module

public import EvenPowerDigits.Dimension.Paper.Results
public import EvenPowerDigits.Exceptions

@[expose] public section


/-! Specialization to decimal words. The proof of the counting bound for
one block uses none of the numerical transfer calculations. -/

namespace EvenPowerDigits

open Finset Filter Real
open scoped Topology

namespace Dim

def decimal (D : Finset ℕ) (hD : D ⊆ range 10) (hm : 2 ≤ D.card) : System where
  p := 2
  prime := Nat.prime_two
  e := 1
  exponent := by decide
  c := 5
  extra := by decide
  unit := by decide
  D := D
  digits := hD
  many := hm

theorem decimal_rate (D : Finset ℕ) (hD : D ⊆ range 10) (hm : 2 ≤ D.card) :
    (decimal D hD hm).ν = log D.card - log 2 := by
  rw [Paper.class_rate,show (decimal D hD hm).P = 2 from rfl, Nat.cast_ofNat]
  exact max_eq_right (sub_nonneg.mpr (log_le_log (by norm_num) (by exact_mod_cast hm)))

def five := decimal (range 5) (range_mono (by decide)) (by simp)

theorem five_words (j : ℕ) : five.words j = words j := by
  change language 10 (range 5) j = _
  simp [language,words,digit]

theorem five_F (j : ℕ) (u : ℤ) :
    five.F j (u:Level five.P j) = (f j u : ℝ) := by
  rw [f_eq_card,Int.cast_natCast,System.F,System.fiber,five_words,fiber]
  congr 2
  apply filter_congr
  intro w _
  change (w : ZMod (2^j)) = (u:ZMod (2^j)) ↔ _
  rw [← Int.cast_natCast,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

theorem five_rate : five.ν = log (5/2) := by
  unfold five
  rw [decimal_rate,card_range,Nat.cast_ofNat,log_div (by norm_num) (by norm_num)]

theorem word_max_limit :
    Tendsto (fun j : ℕ => five.M j ^ (1 / (j:ℝ))) atTop (𝓝 (5/2:ℝ)) := by
  convert (Paper.dimension five).2 using 2
  rw [show five.D.card = 5 by decide,show five.P = 2 from rfl]
  norm_num

theorem suffix_uniform {r : ℝ} (hr : (5:ℝ)/2 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ j u, (f j u : ℝ) ≤ C * r^j := by
  have hp : 0 < r := by linarith
  have hl : five.M_sub.rate < log r := by
    change five.ν < _
    rw [five_rate]
    exact log_lt_log (by norm_num) hr
  obtain ⟨C,_,hC⟩ := five.M_sub.uniform (sub_pos.mpr hl)
  refine ⟨exp C,exp_pos _,fun j u => ?_⟩
  rw [← five_F]
  refine (five.F_le _ _).trans ((hC j).trans_eq ?_)
  rw [add_sub_cancel,exp_add,mul_comm (log r),exp_nat_mul,exp_log hp]

theorem absorb (K : ℕ) {r R : ℝ} (hr : 0 < r) (h : r < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (1+(j:ℝ)^K)*r^j ≤ B*R^j := by
  have hR := hr.trans h
  have h₀ := div_nonneg hr.le hR.le
  have h₁ := (div_lt_one hR).mpr h
  obtain ⟨B,hB⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).add
    (tendsto_pow_const_mul_const_pow_of_lt_one K h₀ h₁)).bddAbove_range
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun j => ?_⟩
  apply (div_le_iff₀ (pow_pos hR _)).mp
  refine le_trans ?_ ((hB (Set.mem_range_self j)).trans (le_max_right _ _))
  simp only [div_pow]
  exact le_of_eq (by ring)

end Dim

/-- Theorem 1.3, the word count, also valid at length zero. -/
theorem one_block_words (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : ℤ,
      ((exceptional j u K).card : ℝ) ≤ C * ((5/2:ℝ) * (5:ℝ)^δ)^j := by
  have hR : (5:ℝ)/2 < 5/2 * (5:ℝ)^δ :=
    lt_mul_of_one_lt_right (by norm_num) (one_lt_rpow (by norm_num) hδ)
  obtain ⟨r,hr,h⟩ := exists_between hR
  obtain ⟨C,hC,hf⟩ := Dim.suffix_uniform hr
  have hr' : 0 < r := by linarith
  obtain ⟨B,hB,hb⟩ := Dim.absorb K hr' h
  refine ⟨C*B,by positivity,fun j u => ?_⟩
  refine (exceptional_le j u K (by positivity) (hf j)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hb j) hC.le]

/-- Theorem 1.3, the power count for every real cutoff X ≥ 2. -/
theorem one_block_counting {ε : ℝ} (hε : 0 < ε) : CountingBound (1-logb 5 2+ε) := by
  have h : (5:ℝ)/2 < (5:ℝ)^(1-logb 5 2+ε) := by
    rw [rpow_add (by norm_num),rpow_sub (by norm_num),rpow_one,
      rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    exact lt_mul_of_one_lt_right (by norm_num) (one_lt_rpow (by norm_num) hε)
  obtain ⟨r,hr,hgap⟩ := exists_between h
  obtain ⟨C,hC,hf⟩ := Dim.suffix_uniform hr
  have he : logb 5 2 < 1 := by
    rw [logb_lt_iff_lt_rpow (by norm_num) (by norm_num),rpow_one]
    norm_num
  exact counting_of_f_upper (by linarith) hC hf (by linarith) hgap

end EvenPowerDigits
