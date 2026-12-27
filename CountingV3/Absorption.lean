module

public import CountingV3.Residual

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! An explicit uniform threshold for absorbing the residual. The
threshold is independent of the induction constant. -/
variable {i j : ℕ} {p b d C D E m : ℝ}

def loss (r : ℕ) (p b d D E : ℝ) :=
  D^(p-2) * ((D*b^r)^(2*p/3.5) * ((d^r)^(p*(3/7:ℝ))*E))

theorem loss_eq (r : ℕ) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D) (hE : 0 < E)
    (hc : 0 < C) (hm : 0 < m) (p : ℝ) (j : ℕ) :
    (D*b^j)^(p-2)*((D*b^r*b^j)^(2*p/3.5) *
      ((C*d^r*d^j)^(p*(3/7:ℝ)) * (E*(variance m)^j))) =
    loss r p b d D E * (contraction b d p 3.5 m)^j * C^(p*(3/7:ℝ)) * (d^(j+j))^p := by
  unfold loss contraction variance
  apply Real.log_injOn_pos
  · rw [Set.mem_Ioi]; positivity
  · rw [Set.mem_Ioi]; positivity
  repeat first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_div (by positivity) (by positivity)]
    | rw [Real.log_pow]
    | rw [Nat.cast_add]
    | rw [Nat.cast_ofNat]
  ring

theorem absorb (r : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) (hD : 0 < D) (hE : 0 < E)
    (hp : 2 ≤ p) (hm : 0 < m) (h : contraction b d p 3.5 m < 1) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, j ≤ i → i ≤ j+r → ∀ C : ℝ, 1 ≤ C →
      (D*b^j)^(p-2)*((D*b^i)^(2*p/3.5) *
        ((C*d^i)^(p*(3/7:ℝ)) * (E*(variance m)^j))) ≤
        (1/2 * (C*d^(i+j)))^p := by
  have hb' := zero_lt_one.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  have hp' : 0 < p := by linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold contraction; positivity) h).const_mul (loss r p b d D E)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^p)))
  refine ⟨n,fun j hj i hi hi' C hc => ?_⟩
  have hc' := zero_lt_one.trans_le hc
  have h₀ (a A : ℝ) (ha : 1 ≤ a) (hA : 0 < A) : A*a^i ≤ A*a^r*a^j := by
    rw [mul_assoc,mul_comm (a^r),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hi') hA.le
  have hv : 0 < variance m := by unfold variance; positivity
  refine le_trans (b := (D*b^j)^(p-2)*((D*b^r*b^j)^(2*p/3.5) *
      ((C*d^r*d^j)^(p*(3/7:ℝ)) * (E*(variance m)^j)))) ?_ ?_
  · have hh := h₀ b D hb hD
    have hg := h₀ d C hd hc'
    gcongr
  rw [loss_eq r hb' hd' hD hE hc' hm,← mul_assoc (1/2:ℝ),
    Real.mul_rpow (by positivity : 0 ≤ (1/2:ℝ)*C) (by positivity : 0 ≤ d^(i+j)),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hc'.le]
  have h₁ := (hn j hj).le
  have h₂ : C^(p*(3/7:ℝ)) ≤ C^p := rpow_le_rpow_of_exponent_le hc (by linarith)
  have h₃ : d^(j+j) ≤ d^(i+j) := pow_le_pow_right₀ hd (by omega)
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (rpow_le_rpow (by positivity) h₃ hp'.le) (by positivity) (by positivity)

end
end CountingV3.Slope
