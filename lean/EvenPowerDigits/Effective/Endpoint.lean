import EvenPowerDigits.Effective.Windows
import EvenPowerDigits.Explicit.Bounds

namespace EvenPowerDigits.Effective

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {N : ℝ} {L : ℕ}

theorem cutoff (hn : 1 ≤ N) (hl : L = Nat.log 5 ⌊N⌋₊) :
    ⌊N⌋₊+1 ≤ 5^(L+1) ∧ (L:ℝ) ≤ logb 5 N ∧ (5/2:ℝ)^L ≤ N^(1-logb 5 2) := by
  have hn' := zero_lt_one.trans_le hn
  have hx : (5:ℝ)^L ≤ N := by
    refine le_trans (b := (⌊N⌋₊:ℝ)) ?_ (Nat.floor_le hn'.le)
    rw [hl]
    exact_mod_cast Nat.pow_log_le_self 5 (Nat.floor_pos.mpr hn).ne'
  have he : (5:ℝ)^(1-logb 5 2) = 5/2 := by
    rw [rpow_sub (by norm_num),rpow_one,rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have he' : 0 ≤ 1 - logb 5 2 := by
    rw [sub_nonneg,logb_le_iff_le_rpow (by norm_num) (by norm_num),rpow_one]
    norm_num
  refine ⟨hl ▸ Nat.lt_pow_succ_log_self (by decide) _,
    (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 5) hn').mpr (by rwa [rpow_natCast]),?_⟩
  rw [← he,← rpow_mul_natCast (by norm_num),mul_comm,rpow_natCast_mul (by norm_num)]
  exact rpow_le_rpow (by positivity) hx he'

theorem endpoint_of_window (hw : ∀ j u, (f j u : ℝ) ≤ 1.8 * 2.500012^j) (hn : 1 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => admissible (2^m)).card:ℝ) ≤ 10*N^(1-logb 5 2)+1 ∧
    ∀ K, (((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card:ℝ) ≤
      80 * (logb 5 N + 1)^K * N^(1-logb 5 2)+1 := by
  let L := Nat.log 5 ⌊N⌋₊
  obtain ⟨hX,hL,hN⟩ := cutoff hn (show L = _ from rfl)
  constructor
  · have hh := sum_bound hX (by norm_num : (0:ℝ) ≤ 6) (fun l _ => (per_window hw l).1)
    rw [powerCount_succ] at hh
    simp_rw [admissible_iff]
    linarith only [hh,hN]
  intro K
  have hh (l) (hl : l ≤ L) :
      ((good K l).card:ℝ) ≤ 48 * ((L:ℝ)+1)^K * (5/2)^l := by
    refine ((per_window hw l).2 K).trans ?_
    gcongr
  have hu := sum_bound hX (by positivity) hh
  rw [powerCount_succ,← mul_assoc,show (5/3:ℝ)*48=80 by norm_num] at hu
  refine hu.trans ?_
  have := logb_nonneg (by norm_num : (1:ℝ) < 5) hn
  gcongr

theorem numerical_exponent : 1 - logb 5 2 < 0.56932344305 := by
  apply (rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 5)).mp
  rw [rpow_sub (by norm_num),rpow_one,rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  exact (by norm_num [Explicit.L] : (5:ℝ)/2 < Explicit.L).trans Explicit.rate

theorem explicit_of_window (hw : ∀ j u, (f j u : ℝ) ≤ 1.8 * 2.500012^j) (hn : 5 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => admissible (2^m)).card:ℝ) ≤
      11 * N^(0.56932344305:ℝ) + logb 5 N + 2 ∧
    ∀ K, (((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card:ℝ) ≤
      84 * (logb 5 N + 2)^K * N^(0.56932344305:ℝ) + logb 5 N + 2 := by
  have hn' : 1 ≤ N := by linarith
  have hn₀ := zero_lt_one.trans_le hn'
  have hl := logb_nonneg (by norm_num : (1:ℝ) < 5) hn'
  have he := rpow_le_rpow_of_exponent_le hn' numerical_exponent.le
  obtain ⟨h₁,h₂⟩ := endpoint_of_window hw hn'
  constructor
  · linarith only [h₁,he,hl,show 0 ≤ N^(0.56932344305:ℝ) by positivity]
  intro K
  have hs : 80 * (logb 5 N + 1)^K * N^(1-logb 5 2) ≤
      84 * (logb 5 N + 2)^K * N^(0.56932344305:ℝ) := by
    gcongr <;> norm_num
  linarith only [hs,h₂ K,hl]

end
end EvenPowerDigits.Effective
