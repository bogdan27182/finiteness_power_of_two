module

public import EvenPowerDigits.Dimension.Balls
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-! The limiting dimensions. Interpolate the negative logarithms between
successive multiples of the exponent of the prime in the base. -/

namespace EvenPowerDigits.Dim

open Real Filter
open scoped Topology

theorem interpolate {e : ℕ} (he : 0 < e) {f : ℕ → ℝ} (hf : Monotone f) {L : ℝ}
    (h : Tendsto (fun n : ℕ => f (e*n) / n) atTop (𝓝 L)) :
    Tendsto (fun t : ℕ => f t / t) atTop (𝓝 (L/e)) := by
  let k := fun t => t / e
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n*e)] with t ht
    exact (Nat.le_div_iff_mul_le he).mpr ht
  have hk' : Tendsto (fun t => k t + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hk
  have h₁ (t) : e*k t ≤ t := Nat.mul_div_le _ _
  have h₂ (t) : t < e*(k t + 1) := by
    unfold k
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt t he
    have := Nat.div_add_mod t e
    omega
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hzero : Tendsto (fun t : ℕ => 1 / (t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hk₁ : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 (1/(e:ℝ))) := by
    have h₃ : Tendsto (fun t : ℕ => 1/(e:ℝ) - 1/t) atTop (𝓝 (1/(e:ℝ))) := by
      simpa using (tendsto_const_nhds (x := 1/(e:ℝ))).sub hzero
    refine h₃.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hh : (t:ℝ) < (e:ℝ)*(k t + 1) := by exact_mod_cast h₂ t
      rw [sub_le_iff_le_add, ← add_div,div_le_div_iff₀ he' (by positivity)]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [div_le_div_iff₀ (by positivity : 0 < (t:ℝ)) he',one_mul,mul_comm]
      exact_mod_cast h₁ t
  have hk₂ : Tendsto (fun t : ℕ => ((k t+1:ℕ):ℝ)/t) atTop (𝓝 (1/(e:ℝ))) := by
    simpa [add_div] using hk₁.add hzero
  have aux (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
      (hg' : Tendsto (fun t : ℕ => (g t:ℝ)/t) atTop (𝓝 (1/(e:ℝ)))) :
      Tendsto (fun t : ℕ => f (e*g t) / t) atTop (𝓝 (L/e)) := by
    rw [← mul_one_div L]
    apply ((h.comp hg).mul hg').congr'
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
    exact div_mul_div_cancel₀ (by positivity : (g t:ℝ) ≠ 0)
  exact (aux k hk hk₁).squeeze' (aux _ hk' hk₂)
    (Eventually.of_forall fun t => div_le_div_of_nonneg_right (hf (h₁ t)) (by positivity))
    (Eventually.of_forall fun t => div_le_div_of_nonneg_right (hf (h₂ t).le) (by positivity))

namespace System

variable (S : System) {q : ℝ}

theorem prime_gt : 1 < (S.p:ℝ) := by exact_mod_cast S.prime.one_lt

theorem prime_log : 0 < log S.p := log_pos S.prime_gt

noncomputable def σ := (log S.D.card - S.ν) / log S.p / S.e

noncomputable def τ (hq : 1 < q) := (q*log S.D.card - (S.Q_sub hq).rate) / log S.p / S.e

noncomputable def star := min 1 (logb S.p S.D.card / S.e)

theorem max_limit : Tendsto (fun t : ℕ => -logb S.p (S.maxMass t) / t) atTop (𝓝 S.σ) := by
  refine interpolate S.exponent (f := fun t => -logb S.p (S.maxMass t))
    (fun t u hu => neg_le_neg ((logb_le_logb S.prime_gt
      (S.max_pos _) (S.max_pos _)).mpr (S.max_anti hu))) ?_
  apply (((tendsto_const_nhds (x := log S.D.card)).sub S.M_sub.tends).div_const
    (log S.p)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [max_multiple,logb,log_div (S.M_sub.pos _).ne' (pow_pos S.D_pos _).ne',log_pow]
  have hp := S.prime_log
  field_simp
  ring

theorem moment_limit (hq : 1 < q) :
    Tendsto (fun t : ℕ => -logb S.p (S.moment q t) / t) atTop (𝓝 (S.τ hq)) := by
  refine interpolate S.exponent (f := fun t => -logb S.p (S.moment q t))
    (fun t u hu => neg_le_neg ((logb_le_logb S.prime_gt
      (S.moment_pos _ _) (S.moment_pos _ _)).mpr (S.moment_anti hq hu))) ?_
  apply (((tendsto_const_nhds (x := q * log S.D.card)).sub (S.Q_sub hq).tends).div_const
    (log S.p)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [moment_multiple,logb,log_div ((S.Q_sub hq).pos _).ne'
    (rpow_pos_of_pos (pow_pos S.D_pos _) q).ne',log_rpow (pow_pos S.D_pos _),log_pow]
  have hp := S.prime_log
  field_simp
  ring

/-- The two elementary lower bounds on M suffice for the upper bound on σ.
This comparison is independent of either proof of the dimension theorem. -/
theorem σ_le_star : S.σ ≤ S.star := by
  have he : (0:ℝ) < S.e := by exact_mod_cast S.exponent
  have hp := S.prime_log
  have hP : log S.P = S.e * log S.p := by rw [P,Nat.cast_pow,log_pow]
  unfold σ star logb
  apply le_min
  · rw [div_le_iff₀ he,div_le_iff₀ hp]
    linarith [S.ν_mean]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_self _ S.ν_nonneg) hp.le) he.le

theorem σ_nonneg : 0 ≤ S.σ := by
  refine ge_of_tendsto' S.max_limit fun t => ?_
  have h := (logb_le_logb S.prime_gt (S.max_pos t) (S.max_pos 0)).mpr
    (S.max_anti (Nat.zero_le t))
  rw [S.max_zero,logb_one] at h
  exact div_nonneg (neg_nonneg.mpr h) (by positivity)

theorem compare_moments (hq : 1 < q) :
    S.σ ≤ S.τ hq / (q-1) ∧ S.τ hq / (q-1) ≤ q / (q-1) * S.σ ∧ S.σ ≤ S.star := by
  have hh (t : ℕ) (r : ℝ) :
      logb S.p (S.maxMass t ^ r) = r * logb S.p (S.maxMass t) := by
    rw [logb,logb,log_rpow (S.max_pos _),mul_div_assoc]
  have hp := sub_pos.mpr hq
  refine ⟨(le_div_iff₀' hp).mpr ?_,?_,S.σ_le_star⟩
  · apply le_of_tendsto_of_tendsto' (S.max_limit.const_mul (q-1)) (S.moment_limit hq)
    intro t
    have hu := (logb_le_logb S.prime_gt (S.moment_pos _ _)
      (rpow_pos_of_pos (S.max_pos t) (q-1))).mpr (S.moment_upper hq t)
    rw [hh] at hu
    rw [← mul_div_assoc,mul_neg]
    exact div_le_div_of_nonneg_right (neg_le_neg hu) (by positivity)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_of_tendsto_of_tendsto' (S.moment_limit hq) (S.max_limit.const_mul q)
  intro t
  have hl := (logb_le_logb S.prime_gt (rpow_pos_of_pos (S.max_pos t) q)
    (S.moment_pos _ _)).mpr (S.moment_lower t)
  rw [hh] at hl
  rw [← mul_div_assoc,mul_neg]
  exact div_le_div_of_nonneg_right (neg_le_neg hl) (by positivity)

end System
end EvenPowerDigits.Dim
