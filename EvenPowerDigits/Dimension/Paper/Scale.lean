module

public import EvenPowerDigits.Dimension.Paper.Path
public import EvenPowerDigits.Dimension.Expansion

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable {p δ : ℝ}

/-- A fixed power loss can be absorbed at any positive exponential rate. -/
theorem absorb (hp : 1 < p) (hδ : 0 < δ) (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k < p^(δ*n) := by
  have ha := one_lt_rpow hp hδ
  have hp' := zero_lt_one.trans hp
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by positivity) (inv_lt_one_of_one_lt₀ ha)).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n:ℝ)^k * (p^δ)⁻¹^n) < 1 at hn
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)] at hn
  rwa [rpow_mul_natCast hp'.le]

theorem absorb_const (hp : 1 < p) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < p^(δ*n) := by simpa using absorb hp hδ 0 C

theorem depth_mono {a : ℕ} (ha : 0 < a) : Tendsto (fun n : ℕ => a*n) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hn.trans (Nat.le_mul_of_pos_left _ ha)

variable (S : System) {ε : ℝ} {M s L L₀ m : ℕ}

theorem decay_exists (hε : 0 < ε) : ∃ L₀ ≥ 1, Decay S ε L₀ := by
  have hh := S.max_limit.eventually (lt_mem_nhds (show S.σ-ε < S.σ by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop 1))
  refine ⟨L,(hL L le_rfl).2,?_⟩
  intro t ht
  obtain ⟨h,hh⟩ := hL t ht
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from hh)
  have := (lt_div_iff₀ hp).mp h
  exact (logb_le_iff_le_rpow S.prime_gt (S.max_pos t)).mp (by linarith)

structure Scale (ε : ℝ) (s L₀ : ℕ) : Prop where
  positive : 0 < ε
  start : 1 ≤ L₀
  decay : Decay S ε L₀
  size : L₀+S.e ≤ s
  log_cost : 3*(s:ℝ)^2*logb 2 S.p + 4 < (S.p:ℝ)^(ε*s/4)
  short_cost : (L₀:ℝ)+4*S.e < ε*s

theorem scales (hε : 0 < ε) : ∃ L₀ s, Scale S ε s L₀ := by
  obtain ⟨L₀,hL,hd⟩ := decay_exists S hε
  obtain ⟨s,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (L₀+S.e)).and
    ((absorb S.prime_gt (by positivity : 0 < ε/4) 2 (3*logb 2 S.p+4)).and
    (eventually_linear hε (L₀+4*(S.e:ℝ))))).exists
  refine ⟨L₀,s,hε,hL,hd,h₁,?_,h₃⟩
  rw [show ε/4*s = ε*s/4 by ring] at h₂
  have h : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  nlinarith [one_le_pow₀ h (n := 2)]

namespace Scale

variable {S}

theorem one (h : Scale S ε s L₀) : 1 ≤ s := h.start.trans
  ((Nat.le_add_right _ _).trans h.size)

theorem log_exact (h : Scale S ε s L₀) :
    4*logb S.p (3*(s:ℝ)^2*logb 2 S.p + 4) / s < ε := by
  have hp := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s from h.one)
  have := (logb_lt_iff_lt_rpow S.prime_gt (by positivity)).mpr h.log_cost
  exact (div_lt_iff₀ hs).mpr (by linarith)

theorem power (h : Scale S ε s L₀) (hm : m*s = M) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 3*(s:ℝ)^2*logb 2 S.p+4) (hL : L ≤ 2*m) :
    a^L ≤ (S.p:ℝ)^(ε*M/2) := by
  have hp := zero_lt_one.trans S.prime_gt
  have hε := h.positive
  refine (pow_le_pow_left₀ ha (ha'.trans h.log_cost.le) L).trans ?_
  rw [← rpow_mul_natCast hp.le]
  apply rpow_le_rpow_of_exponent_le S.prime_gt.le
  have he : (m:ℝ)*s = M := by exact_mod_cast hm
  have hL' : (L:ℝ) ≤ 2*m := by exact_mod_cast hL
  rw [← he]
  linarith [mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ ε*s/4)]

theorem two (h : Scale S ε s L₀) (hm : m*s = M) (hL : L ≤ 2*m) :
    (2:ℝ)^L ≤ (S.p:ℝ)^(ε*M/2) := by
  have hp := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  exact h.power hm (by norm_num) (by linarith [show 0 < 3*(s:ℝ)^2*logb 2 S.p+1 by positivity]) hL

theorem cost (h : Scale S ε s L₀) (hm : m*s = M) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 3*(s:ℝ)^2*logb 2 S.p+4) (hL : L ≤ 2*m) :
    a^L ≤ (S.p:ℝ)^(ε*M) :=
  (h.power hm ha ha' hL).trans (rpow_le_rpow_of_exponent_le S.prime_gt.le
    (half_le_self (mul_nonneg h.positive.le (Nat.cast_nonneg _))))

theorem cost₁ (h : Scale S ε s L₀) (hm : m*s = M) :
    (2*(s:ℝ)^2*logb 2 S.p)^m ≤ (S.p:ℝ)^(ε*M) := by
  have hp := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  exact h.cost hm (by positivity) (by linarith [show 0 ≤ (s:ℝ)^2*logb 2 S.p by positivity]) (by omega)

theorem cost₂ (h : Scale S ε s L₀) (hm : m*s = M) (hL : L ≤ 2*m) :
    (3*(s:ℝ)*logb 2 S.p)^L ≤ (S.p:ℝ)^(ε*M) := by
  have hp := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  have hs : (1:ℝ) ≤ s := by exact_mod_cast h.one
  refine h.cost hm (by positivity) ?_ hL
  nlinarith [mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ (s:ℝ)^2 by nlinarith) hp.le]

end Scale

end
end EvenPowerDigits.Dim.Paper
