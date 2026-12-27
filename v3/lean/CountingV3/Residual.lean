import CountingV3.FiberBounds
import CountingV3.MeanHolder

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Estimate the p-th moment of the residual using Hölder in the lower
digits. The constants here are independent of the translation. -/
variable {i j k : ℕ} {S : PairGrid.Class} {b D p : ℝ}

theorem N_down (h : j ≤ i) (p : ℝ) (f : R5 j → ℝ) :
    N p (fun a : R5 i => f a.val) = N p f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold N
  rw [← av_down (j := l) (fun u => f u ^ p)]
  rfl

theorem residual (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hi : 8 ≤ i) (h : j ≤ i) (hk : k ≤ j) (hp : 2 ≤ p)
    {A : R5 j → ℝ} (hA : ∀ x ξ, ‖ft (phi j x) ξ‖ ≤ A ξ)
    (J : ℕ) (x : ℝ) :
    av (fun a => |high k (Z S (i+j) J x) a|^p) ≤
      (D*b^j)^(p-2)*((D*b^i)^(2*p/3.5) *
        (N p (Z S i J x) ^ (p*(3/7:ℝ)) * N 1.75 (noise k A))) := by
  have hb' := zero_lt_one.trans_le hb
  have hd : 0 ≤ D := le_trans (by positivity) hD.1
  let R (a : R5 i) := noise k A a.val
  have hg (a) : 0 ≤ R a := noise_nn ..
  have hh := mixed hp (Z_nn S i J x) hg (by positivity) (sup_Z hb hD i J x)
  unfold R at hh
  rw [N_down h] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [av_join (i := i) (j := j),← av_mul]
  refine av_mono fun a => ?_
  have h₀ := interpolate hp (fun _ => abs_nonneg _) (mul_nonneg (by positivity) (Z_nn ..))
    (high_top hb hD hi h hk J x a) (high_sq (S := S) hi h hk hA J x a)
  refine h₀.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (Z_nn ..)]
  have he : Z S i J x a ^ p = Z S i J x a ^ (p-2) * Z S i J x a ^ 2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (Z_nn ..) (by linarith : 0 ≤ p-2) (by norm_num),
      sub_add_cancel]
  rw [he]
  ring

def variance (d : ℝ) := 2.56365*d^2

def UniformNoise (k : ℕ) :=
  ∃ E : ℝ, 0 < E ∧ ∀ j : ℕ, ∃ A : R5 j → ℝ, (∀ x ξ, ‖ft (phi j x) ξ‖ ≤ A ξ) ∧
    N 1.75 (noise k A) ≤ E*(variance 1.761024)^j

theorem uniform_noise (h₂ : Grid 2 (√2.56365)) (h₇ : Grid 3.5 1.761024) (k : ℕ) :
    UniformNoise k := by
  have hd : 1 ≤ √2.56365 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨B,hB,h⟩ := growth (by norm_num) hd h₂
  obtain ⟨C,hC,h'⟩ := growth (by norm_num) (by norm_num) h₇
  have hc := cost_nonneg 1
  have hB' := zero_lt_one.trans_le hB
  have hC' := zero_lt_one.trans_le hC
  refine ⟨4*((2+cost 1)*B)^2*((5^k:ℝ)^(1/1.75:ℝ)*C^2),by positivity,fun j => ?_⟩
  obtain ⟨A,hA,h₀⟩ := max_energy hd hB h j
  refine ⟨A,hA,(noise_norm A k (by positivity) (h' j 0)).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans (le_of_eq ?_)
  unfold variance
  rw [mul_pow _ _ 2,mul_pow C _ 2,mul_pow _ _ j,← pow_mul (√2.56365),Nat.mul_comm j 2,
    pow_mul,Real.sq_sqrt (by norm_num),← pow_mul (1.761024:ℝ) j 2,Nat.mul_comm j 2,pow_mul]
  ring

end
end CountingV3.Slope
