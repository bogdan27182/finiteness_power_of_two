module

public import CountingV3.Average
public import CountingV3.Reduction
public import EvenPowerDigits.Orthogonality

@[expose] public section


/-! A second route to a strict saving over one half for most steps.
Only the carry bound, orthogonality and the transfer theorem are needed. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped ComplexConjugate Classical

theorem orthogonal_range {s : ℕ} {c : ℤ} {V W : ℕ}
    (hv : V < 10^s ∧ (2:ℤ)^s ∣ (V:ℤ)-c) (hw : W < 10^s ∧ (2:ℤ)^s ∣ (W:ℤ)-c) :
    (∑ i : ZMod (5^s), e ((i.val:ℝ)*V/10^s) * conj (e ((i.val:ℝ)*W/10^s))) =
      if V = W then (5:ℂ)^s else 0 := by
  by_cases he : V = W
  · subst W
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,ZMod.card]
  have hd : (2:ℤ)^s ∣ (V:ℤ)-W := by
    simpa using dvd_sub hv.2 hw.2
  obtain ⟨d,hd⟩ := hd
  have hn : ¬ (↑((5:ℕ)^s) : ℤ) ∣ d := by
    intro h
    have hh : (↑((10:ℕ)^s) : ℤ) ∣ (V:ℤ)-W := by
      rw [hd,show (10:ℕ) = 2*5 by decide,mul_pow,Nat.cast_mul]
      exact mul_dvd_mul (by simp) h
    exact he ((Nat.modEq_of_dvd hh).eq_of_lt_of_lt
      hw.1 hv.1).symm
  have h₀ := orthogonal (N := 5^s) (by positivity) d
  rw [if_neg hn] at h₀
  rw [if_neg he,← h₀,dirichlet]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ ?_
  · intro j hj
    exact ⟨j,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩
  · intro i _
    have hc (x : ℝ) : conj (e x) = e (-x) := by
      rw [e,e,← Complex.exp_conj]
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
    rw [hc,← e_add,← sub_eq_add_neg,← sub_div,← mul_sub]
    have hr : (V:ℝ) - W = 2^s*d := by exact_mod_cast hd
    rw [hr,show (10:ℝ) = 2*5 by norm_num,mul_pow,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    field_simp

theorem orthogonal_fiber {s : ℕ} {c : ℤ} {V W : ℕ}
    (hv : V ∈ fiber s c) (hw : W ∈ fiber s c) :
    (∑ i : ZMod (5^s), e ((i.val:ℝ)*V/10^s) * conj (e ((i.val:ℝ)*W/10^s))) =
      if V = W then (5:ℂ)^s else 0 :=
  orthogonal_range (c := c)
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩

theorem parseval (s : ℕ) (c : ℤ) :
    (∑ i, ‖transform s c i‖ ^ 2) = (5:ℝ)^s * (fiber s c).card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,transform,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _v ∈ fiber s c, (5:ℂ)^s := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_comm]
      refine (sum_eq_single_of_mem v hv (fun w hw hn => ?_)).trans ?_
      · rw [orthogonal_fiber hv hw,if_neg hn.symm]
      · rw [orthogonal_fiber hv hv,if_pos rfl]
    _ = _ := by simp [mul_comm]

private theorem elementary_moment {x : ℝ} (hx : 0 ≤ x) : x ^ q ≤ 1 + x^2 := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h (by norm_num [q])).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hh := Real.rpow_le_rpow_of_exponent_le h
    (by norm_num [q] : q ≤ ((2:ℕ):ℝ))
  rw [Real.rpow_natCast] at hh
  exact hh.trans (le_add_of_nonneg_left zero_le_one)

theorem second_moment : TransformBound 1.58114 := by
  obtain ⟨A,hA,h⟩ := carry_bound
  refine ⟨(1+A)^(1/q),by positivity,?_⟩
  intro s c
  let f := fun i => ‖transform s c i‖
  let m := (1.58114:ℝ)^s
  have hm : 0 < m := by unfold m; positivity
  have hc : ((fiber s c).card:ℝ) ≤ A * m^2 := by
    unfold m
    rw [← pow_mul,mul_comm s 2,pow_mul]
    refine (h s c).trans ?_
    gcongr; norm_num
  have h₂ : (∑ i, (f i / m)^2) ≤ (5:ℝ)^s*A := by
    simp_rw [div_pow]
    rw [← sum_div,div_le_iff₀ (by positivity)]
    unfold f
    rw [parseval,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h₃ : (∑ i, (f i / m)^q) ≤ (5:ℝ)^s*(1+A) := by
    refine le_trans (sum_le_sum fun i _ =>
      elementary_moment (show 0 ≤ f i / m from div_nonneg (norm_nonneg _) hm.le)) ?_
    rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith
  change lp f ≤ _ * _ * m
  rw [← div_le_iff₀ hm,← lp_div f (fun _ => norm_nonneg _) hm,lp,
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg
    (div_nonneg (norm_nonneg _) hm.le) _) h₃ (by norm_num [q])

theorem parseval_rate (X : ℝ) :
    ((3.952852:ℝ) ^ t 3.51295 X) ^ q ≤
      (0.999998:ℝ) ^ L 3.51295 X * (R 3.51295 ^ L 3.51295 X) ^ q := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (0.999998:ℝ)⁻¹)
  rw [log_inv] at h
  have hbase : q * (3.51295 * log 3.952852) ≤ log 0.999998 + q * log (R 3.51295) := by
    rw [logR,q]
    linarith only [h,log3952852.2,log2500001.1,log5000000.2]
  have hr := posR 3.51295
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_rpow (by positivity),log_pow,log_pow,log_pow]
  have hb := mul_le_mul_of_nonneg_right (block_le (by norm_num : (3:ℝ) ≤ 3.51295) X)
      (log_pos (by norm_num : (1:ℝ) < 3.952852)).le
  linarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) (L 3.51295 X)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ q by norm_num [q])]

theorem most_steps_parseval : MostSteps 3.51295 0.4978529 0.999998 :=
  most_steps (by norm_num) (by norm_num) (by norm_num)
    (by rw [logR]; linarith only [log5000000.1,log2500001.2]) parseval_rate
    (transfer (by norm_num) (by norm_num))
    (averaged_sum (by norm_num) (by norm_num) (by norm_num) second_moment)

end
end CountingV3
