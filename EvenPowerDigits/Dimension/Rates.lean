module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Rates of positive submultiplicative sequences. We take logarithms of
the integer counts before normalizing them to probability masses. -/

namespace EvenPowerDigits.Dim

open Real Filter Finset
open scoped Topology

structure Submult (u : ℕ → ℝ) : Prop where
  one : ∀ n, 1 ≤ u n
  sub : ∀ n m, u (n+m) ≤ u n * u m

namespace Submult

variable {u : ℕ → ℝ} (h : Submult u)

include h in
theorem pos (n : ℕ) : 0 < u n := zero_lt_one.trans_le (h.one n)

include h in
theorem logs : Subadditive (fun n => log (u n)) := by
  intro n m
  rw [← log_mul (h.pos n).ne' (h.pos m).ne']
  exact log_le_log (h.pos _) (h.sub _ _)

noncomputable def rate := h.logs.lim

include h in
theorem bdd : BddBelow (Set.range fun n => log (u n) / (n:ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (log_nonneg (h.one n)) (by positivity)

theorem tends : Tendsto (fun n => log (u n) / (n:ℝ)) atTop (𝓝 h.rate) :=
  h.logs.tendsto_lim h.bdd

theorem nonneg : 0 ≤ h.rate := by
  apply ge_of_tendsto h.tends
  exact Eventually.of_forall fun n => div_nonneg (log_nonneg (h.one _)) (by positivity)

theorem lower (n : ℕ) : exp (h.rate * n) ≤ u n := by
  by_cases hn : n = 0
  · simpa [hn] using h.one 0
  rw [← Real.le_log_iff_exp_le (h.pos n)]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (h.logs.lim_le_div h.bdd hn)

theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, u n ≤ exp ((h.rate+ε)*n) := by
  filter_upwards [h.tends.eventually (gt_mem_nhds (show h.rate < h.rate+ε by linarith)),
    eventually_gt_atTop 0] with n hl hn
  exact (Real.log_le_iff_le_exp (h.pos _)).mp
    ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hl).le

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, u n ≤ exp (C+(h.rate+ε)*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.upper hε)
  let C := ∑ i ∈ range N, log (u i)
  have hc : 0 ≤ C := sum_nonneg fun i _ => log_nonneg (h.one _)
  refine ⟨C,hc,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · apply (Real.log_le_iff_le_exp (h.pos _)).mp
    exact (single_le_sum (f := fun i => log (u i)) (fun i _ => log_nonneg (h.one i))
      (mem_range.mpr hn)).trans (le_add_of_nonneg_right
        (mul_nonneg (add_nonneg h.nonneg hε.le) (Nat.cast_nonneg _)))
  exact (hN n hn).trans (exp_le_exp.mpr (le_add_of_nonneg_left hc))

theorem roots : Tendsto (fun n : ℕ => u n ^ (1 / (n:ℝ))) atTop (𝓝 (exp h.rate)) := by
  convert h.tends.rexp using 1
  ext n
  rw [Real.rpow_def_of_pos (h.pos _),mul_one_div]

end Submult
end EvenPowerDigits.Dim
