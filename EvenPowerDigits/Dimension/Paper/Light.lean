module

public import EvenPowerDigits.Dimension.Paper.Bands

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable (S : System) {q : ℕ}

def threshold (hq : 2 ≤ q) (n : ℕ) :=
  (S.p:ℝ)^(-(S.e*n*Dq S hq + η S hq*n/4))

def light (hq : 2 ≤ q) (n : ℕ) :=
  univ.filter (fun i => S.mass (S.e*n) i < threshold S hq n)

theorem light_sum (hq : 2 ≤ q) (n : ℕ) :
    ∑ i ∈ light S hq n, prob S n q i ≤
      (S.p:ℝ)^(-((q:ℝ)-1)*(S.e*n*Dq S hq + η S hq*n/4)) / S.moment q (S.e*n) := by
  have hp := zero_lt_one.trans S.prime_gt
  unfold prob
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (S.moment_pos _ _).le
  have h₁ : ∑ i ∈ light S hq n, S.mass (S.e*n) i ^ q ≤
      ∑ i ∈ light S hq n, (threshold S hq n)^(q-1) * S.mass (S.e*n) i := by
    refine sum_le_sum fun i hi => ?_
    have h := S.mass_nonneg (S.e*n) i
    have hu : S.mass (S.e*n) i < threshold S hq n := (mem_filter.mp hi).2
    exact (show S.mass (S.e*n) i ^ q = S.mass (S.e*n) i ^ (q-1) * S.mass (S.e*n) i by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hu.le _) h)
  have h₂ : ∑ i ∈ light S hq n, S.mass (S.e*n) i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => S.mass_nonneg _ i)).trans_eq (S.total _)
  rw [← mul_sum,threshold,← rpow_mul_natCast hp.le,Nat.cast_sub (by omega),Nat.cast_one] at h₁
  refine h₁.trans ((mul_le_of_le_one_right (by positivity) h₂).trans_eq ?_)
  congr 1
  ring

theorem light_decay (hq : 2 ≤ q) (hη : 0 < η S hq) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ light S hq n, prob S n q i ≤
      (S.p:ℝ)^(-((q:ℝ)-1)*η S hq*n/8) := by
  have hq' := sub_pos.mpr (order_gt hq)
  have he : (0:ℝ) < S.e := by exact_mod_cast S.exponent
  let a := ((q:ℝ)-1)*η S hq/(8*S.e)
  have ha : 0 < a := by unfold a;positivity
  have ha' : a*(8*S.e) = ((q:ℝ)-1)*η S hq := div_mul_cancel₀ _ (by positivity)
  have hp := zero_lt_one.trans S.prime_gt
  filter_upwards [(depth_mono S.exponent).eventually (moment_band S hq ha)] with n hn
  refine (light_sum S hq n).trans ?_
  rw [div_le_iff₀ (S.moment_pos _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.1 (by positivity))
  rw [← rpow_add hp,← Dq_eq S hq,Nat.cast_mul]
  exact le_of_eq (by congr 1;linarith only [congrArg (fun x : ℝ => x*n) ha'])

theorem heavy_prefixes (hq : 2 ≤ q) (n : ℕ) (i : Level S.p (S.e*n))
    (hi : i ∉ light S hq n) :
    (S.p:ℝ)^(gain S hq * (extraDepth S*n:ℕ)) ≤
      ((shifts S n (extraDepth S*n) i).card:ℝ) := by
  have hb : threshold S hq n ≤ S.mass (S.e*n) i :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [shifts_size S n _ (depths S n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  have hp := zero_lt_one.trans S.prime_gt
  have hd : (S.D.card:ℝ)^n = (S.p:ℝ)^(logb S.p S.D.card * n) := by
    rw [rpow_mul_natCast hp.le,rpow_logb hp S.prime_gt.ne' S.D_pos]
  rw [gain_exact,threshold,hd,← rpow_add hp]
  exact le_of_eq (by congr 1; unfold η; ring)

end
end EvenPowerDigits.Dim.Paper
