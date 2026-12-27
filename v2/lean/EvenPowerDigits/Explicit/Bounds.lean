import EvenPowerDigits.Explicit.Rates
import EvenPowerDigits.Exceptions
import EvenPowerDigits.Search.Bounded

namespace EvenPowerDigits

open Finset
open scoped Classical

theorem admissible_iff (w : ℕ) :
    admissible w ↔ (largePositions w).ncard ≤ 0 := by
  rw [Nat.le_zero, Set.ncard_eq_zero (finite_largePositions w)]
  exact ⟨fun h => Set.eq_empty_of_forall_notMem fun i hi => (h i).not_ge hi,
    fun h i => lt_of_not_ge fun hi => by
      have hm : i ∈ largePositions w := hi
      rw [h] at hm
      exact hm⟩

namespace Explicit

theorem reduction (l K N : ℕ) (h : N < 5^(l+1)) :
    (powerCount K (N+1) : ℝ) ≤
    ((l+2:ℕ):ℝ) + ((exceptional (l+2) 0 K).card : ℝ) := by
  have hh := one_block_count (l+1) K N
  rw [Nat.div_eq_of_lt (by omega : N < 4 * 5^(l+1)),zero_add,mul_one] at hh
  rw [exceptional_zero_residue]
  exact_mod_cast hh

theorem envelope {N : ℝ} (hn : 5 ≤ N) (l : ℕ) (hl : l = Nat.log 5 ⌊N⌋₊) :
    ((l+2:ℕ):ℝ) ≤ Real.logb 5 N + 2 ∧
    C * L^(l+2) ≤ 11 * N^(0.56932344305:ℝ) := by
  have hn' : 0 < N := by linarith
  have hx : (5:ℝ)^l ≤ N := by
    refine le_trans (b := (⌊N⌋₊:ℝ)) ?_ (Nat.floor_le hn'.le)
    rw [hl]
    exact_mod_cast Nat.pow_log_le_self 5 (Nat.floor_pos.mpr (by linarith : 1 ≤ N)).ne'
  constructor
  · have hh := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<5) hn').mpr
      (show (5:ℝ)^(l:ℝ) ≤ N by rwa [Real.rpow_natCast])
    push_cast
    linarith
  have hp := L_pos
  have hc := C_pos
  calc
    C * L^(l+2) = C * L^2 * L^l := by rw [pow_add]; ring
    _ ≤ 11 * ((5:ℝ)^(0.56932344305:ℝ))^l :=
      mul_le_mul bounds.2.2.le (pow_le_pow_left₀ hp.le rate.le _) (by positivity) (by norm_num)
    _ = 11 * ((5:ℝ)^l)^(0.56932344305:ℝ) := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (0.56932344305:ℝ),
        Real.rpow_natCast_mul (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx
      (by norm_num)) (by norm_num)

theorem no_large_digits {v : Array ℕ} (h : checkVector v = true) {N : ℝ} (hn : 5 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => admissible (2^m)).card : ℝ) ≤
      11 * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 := by
  let l := Nat.log 5 ⌊N⌋₊
  obtain ⟨hl,hu⟩ := envelope hn l rfl
  have hr := reduction l 0 ⌊N⌋₊ (Nat.lt_pow_succ_log_self (by decide) _)
  rw [no_exceptions,powerCount_succ] at hr
  have hf := word_bound h (l+2) 0
  rw [f_eq_card, Int.cast_natCast] at hf
  simp_rw [admissible_iff]
  linarith only [hr,hl,hf,hu]

theorem few_large_digits {v : Array ℕ} (h : checkVector v = true) {N : ℝ} (hn : 5 ≤ N) (K : ℕ) :
    (((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card : ℝ) ≤
      84 * (Real.logb 5 N + 2)^K * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 := by
  let l := Nat.log 5 ⌊N⌋₊
  obtain ⟨hl,hu⟩ := envelope hn l rfl
  have hr := reduction l K ⌊N⌋₊ (Nat.lt_pow_succ_log_self (by decide) _)
  rw [powerCount_succ] at hr
  have hp := L_pos
  have hc := C_pos
  have hn' : 0 < N := by linarith
  have h₁ : (1:ℝ) ≤ ((l+2:ℕ):ℝ)^K := one_le_pow₀ (by push_cast; linarith)
  have h₂ : 1 + ((l+2:ℕ):ℝ)^K ≤ 2 * (Real.logb 5 N + 2)^K := by
    linarith only [h₁,pow_le_pow_left₀ (by positivity) hl K]
  have h₃ : 0 ≤ Real.logb 5 N + 2 := by exact le_trans (by positivity) hl
  have hb := (exceptional_le (l+2) 0 K (by positivity) (word_bound h (l+2))).trans
    (mul_le_mul h₂ hu (by positivity) (by positivity))
  linarith only [hr,hl,hb,show 0 ≤ (Real.logb 5 N + 2)^K * N^(0.56932344305:ℝ)
    by positivity]

end Explicit
end EvenPowerDigits
