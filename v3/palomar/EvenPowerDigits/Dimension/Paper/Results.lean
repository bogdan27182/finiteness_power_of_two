module

public import EvenPowerDigits.Dimension.Paper.Repeated
public import EvenPowerDigits.Dimension.Paper.Comparison

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

open scoped Topology

variable (S : System) {q : ℕ} {ε : ℝ}

/-- The two estimates for α force the inequality at the end of Section 5.
The sampling depths n are multiples of es. -/
theorem incompatible_rates (hq : 2 ≤ q) (hη : 0 < η S hq) (hε : 0 < ε)
    (hu : ε ≤ gain S hq/100) :
    3/8 * gain S hq * (1-S.σ) - 9*ε ≤ Dq S hq - S.σ := by
  obtain ⟨L₀,s,h⟩ := scales S hε
  have hs : 0 < s := h.one
  have hk : 1 ≤ S.p^s := pow_pos S.prime.pos _
  have hn := depth_mono (Nat.mul_pos S.exponent hs)
  have hd := depth_mono (extra_pos S)
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (hn.eventually ((small_repeated S hq hη hε hk).and
    (hd.eventually ((moment_band S hq hε).and
      ((eventually_linear hε (s:ℝ)).and (eventually_gt_atTop 0)))))).exists
  let n := S.e*s*i
  let m := extraDepth S*S.e*i
  have hm : m*s = extraDepth S*n := by unfold m n;ring
  obtain ⟨A,H,α,hα,hA,hH,ha,hb,hl,hadd⟩ := h₁
  exact compare_trees S hq n h hm h₄ h₃.le hu h₂.1 hα (fun x hx => (ha x hx).1)
    hA hH hb hl hadd

/-- This proof imports neither the strict energy-decay argument nor its
dimension conclusions. -/
theorem sigma_eq : S.σ = S.star := by
  apply le_antisymm S.σ_le_star
  by_contra! h
  obtain ⟨q,hq,hη,hg,hq'⟩ := choose_q S h
  have hs := sub_pos.mpr (lt_of_lt_of_le h (min_le_left _ _))
  have hz : 0 < gain S hq * (1-S.σ) / 100 := by positivity
  obtain ⟨ε,hε,he⟩ := exists_between hz
  have he' : ε ≤ gain S hq / 100 := by
    linarith only [he,mul_nonneg hg.le S.σ_nonneg]
  have hh := incompatible_rates S hq hη hε he'
  linarith only [hh,hq',he,hε]

theorem class_rate : S.ν = max 0 (log S.D.card - log S.P) := by
  have he : (0:ℝ) < S.e := by exact_mod_cast S.exponent
  have hp := S.prime_log
  have hP : log S.P = S.e * log S.p := by rw [System.P,Nat.cast_pow,log_pow]
  have h := sigma_eq S
  unfold System.σ System.star logb at h
  rw [div_div,div_div] at h
  rw [hP]
  rcases le_total (log S.D.card / (log S.p*S.e)) 1 with hl|hl
  · rw [min_eq_right hl] at h
    have hh := (div_le_one (by positivity)).mp hl
    have ht := (div_left_inj' (by positivity : log S.p*S.e ≠ 0)).mp h
    rw [max_eq_left (by linarith)]
    linarith
  rw [min_eq_left hl,div_eq_iff (by positivity)] at h
  have hh := (one_le_div (by positivity)).mp hl
  rw [max_eq_right (by linarith)]
  linarith

/-- Theorem 5.1 by the two regularizations and the light-leaf comparison. -/
theorem dimension :
    Tendsto (fun t : ℕ => -logb S.p (S.maxMass t) / t) atTop
      (𝓝 (min 1 (logb S.p S.D.card / S.e))) ∧
    Tendsto (fun k : ℕ => S.M k ^ (1 / (k:ℝ))) atTop
      (𝓝 (max 1 ((S.D.card:ℝ)/S.P))) := by
  refine ⟨by simpa only [sigma_eq S,System.star] using S.max_limit,?_⟩
  convert S.M_sub.roots using 2
  change _ = exp S.ν
  rw [class_rate S,exp_monotone.map_max,exp_zero,exp_sub,exp_log S.D_pos,exp_log S.P_pos]

end
end EvenPowerDigits.Dim.Paper
