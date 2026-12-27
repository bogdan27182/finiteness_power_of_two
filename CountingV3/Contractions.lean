module

public import CountingV3.Optimization

@[expose] public section


/-! Section 5. All ten class-dependent strict contraction tests and the
additional test for the five-place weight. The bounds on the weights themselves
are a separate analytic problem. -/
namespace CountingV3
noncomputable section
open Real

def contraction (T D p z d : ℝ) :=
  (T / D) ^ (p - 2 + 2*p/z) * (2.56365 * d^2 / D^2)

private theorem test {T D p z d : ℝ} (ht : 0 < T) (hd : 0 < D) (he : 0 < d)
    (h : (p - 2 + 2*p/z) * (log T - log D) +
      (log 2.56365 + 2 * log d - 2 * log D) < 0) : contraction T D p z d < 1 := by
  apply (log_lt_log_iff (by unfold contraction; positivity) (by norm_num)).mp
  rw [contraction,log_one,log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_div ht.ne' hd.ne',log_div (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  exact h

def contracts (b T u v : ℝ) : Prop :=
  contraction b 3.95541 u 3.5 1.761024 < 1 ∧
  contraction T 4.17643 v 3.5 1.808928 < 1 ∧ 1/u + 1/4.15 < 1/2

theorem contract1 : contracts 4.431 5.316 5.0668 3.2034 := by
  refine ⟨test (by norm_num) (by norm_num) (by norm_num) ?_,
          test (by norm_num) (by norm_num) (by norm_num) ?_,by norm_num⟩
  · linarith only [log4431000.2,log3955410.1,log2563650.2,log1761024.2]
  · linarith only [log5316000.2,log4176430.1,log2563650.2,log1808928.2]

theorem contract2 : contracts 4.452 5.270 4.9151 3.2756 := by
  refine ⟨test (by norm_num) (by norm_num) (by norm_num) ?_,
          test (by norm_num) (by norm_num) (by norm_num) ?_,by norm_num⟩
  · linarith only [log4452000.2,log3955410.1,log2563650.2,log1761024.2]
  · linarith only [log5270000.2,log4176430.1,log2563650.2,log1808928.2]

theorem contract3 : contracts 4.479 5.215 4.7379 3.3702 := by
  refine ⟨test (by norm_num) (by norm_num) (by norm_num) ?_,
          test (by norm_num) (by norm_num) (by norm_num) ?_,by norm_num⟩
  · linarith only [log4479000.2,log3955410.1,log2563650.2,log1761024.2]
  · linarith only [log5215000.2,log4176430.1,log2563650.2,log1808928.2]

theorem contract4 : contracts 4.552 5.114 4.3391 3.5728 := by
  refine ⟨test (by norm_num) (by norm_num) (by norm_num) ?_,
          test (by norm_num) (by norm_num) (by norm_num) ?_,by norm_num⟩
  · linarith only [log4552000.2,log3955410.1,log2563650.2,log1761024.2]
  · linarith only [log5114000.2,log4176430.1,log2563650.2,log1808928.2]

theorem contract5 : contracts 4.6696 5.01223 3.86797 3.82626 := by
  refine ⟨test (by norm_num) (by norm_num) (by norm_num) ?_,
          test (by norm_num) (by norm_num) (by norm_num) ?_,by norm_num⟩
  · linarith only [log4669600.2,log3955410.1,log2563650.2,log1761024.2]
  · linarith only [log5012230.2,log4176430.1,log2563650.2,log1808928.2]

theorem low_contraction :
    contraction ((5:ℝ)^(1/3:ℝ) * 1.711272 * (2.671:ℝ)^(2/3:ℝ))
      4.7163 4.15 3 1.826952 < 1 := by
  apply test (by positivity) (by norm_num) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity)]
  linarith only [log5000000.2,log1711272.2,log2671000.2,log4716300.1,
    log2563650.2,log1826952.2]

theorem mass_tests :
    (2.500001:ℝ)*1.582161 < 3.95541 ∧ (2.639205:ℝ)*1.582161 < 4.17643 ∧
    (1.670547:ℝ)*2.500032 < 4.17643 ∧ (2.9809:ℝ)*1.582161 < 4.7163 ∧
    (5:ℝ)*20.598*33.896*428.878 < 3.27045^12 := by norm_num

theorem projection_ratio :
    2.500001 * √2.56365 * 1.81 * 2.500032 / (3.95541 * 4.7163) < 0.971 := by
  have he : √2.56365 < 1.60115 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [he]

end
end CountingV3
