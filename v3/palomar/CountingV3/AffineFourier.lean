module

public import CountingV3.HighPass

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Fourier expansion of the affine sum. -/
variable {s : ℕ}

theorem norm_neg_product (s : ℕ) (x : ℝ) :
    ‖digitProduct s (-x)‖ = ‖digitProduct s x‖ := by
  have he : digitProduct s (-x) = conj (digitProduct s x) := by
    rw [digitProduct,digitProduct,map_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [e,e,← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]
  rw [he,Complex.norm_conj]

theorem lift_neg (s : ℕ) (x : ℝ) : liftAbs s (-x) = liftAbs s x := by
  unfold liftAbs
  congr 1
  let f (v : ℕ) := (2^s-v)%2^s
  have hp (v) : f v ∈ range (2^s) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  have he (v) (hv : v ∈ range (2^s)) : f v = if v = 0 then 0 else 2^s-v := by
    unfold f
    split
    · simp_all
    · exact Nat.mod_eq_of_lt (by have := mem_range.mp hv; omega)
  have hi (v) (hv : v ∈ range (2^s)) : f (f v) = v := by
    rw [he _ (hp v),he v hv]
    have := mem_range.mp hv
    split_ifs <;> omega
  refine sum_bij' (fun v _ => f v) (fun v _ => f v)
    (fun v _ => hp v) (fun v _ => hp v) hi hi ?_
  intro v hv
  rw [he v hv]
  split
  · subst v
    simpa [neg_div] using norm_neg_product s (x/10^s)
  · rw [← norm_neg_product s ((-x+5^s*v)/10^s),
      show (x+5^s*↑(2^s-v:ℕ))/10^s = -((-x+5^s*v)/10^s)+(↑(1:ℤ):ℝ) by
        rw [Nat.cast_sub (mem_range.mp hv).le,Nat.cast_pow,Nat.cast_ofNat,Int.cast_one,
          show (10:ℝ)=5*2 by norm_num,mul_pow]
        field_simp
        ring,product_period]

theorem phi_neg (x : ℝ) (a : R5 s) : phi s x (-a) = phi s (-x) a := by
  have hh := phi_add s (x-a.val) a (-a)
  rw [add_neg_cancel,sub_add_cancel,phi,ZMod.val_zero,Nat.cast_zero,add_zero] at hh
  rw [← hh,phi,← lift_neg s (x-a.val),neg_sub,sub_eq_neg_add]

def H (c : ℤ) (x : ℝ) (a u : R5 s) :=
  ∑ v ∈ fiber s c, phi s x (a*(v:R5 s)+u)

theorem H_nn (c : ℤ) (x : ℝ) (a u : R5 s) : 0 ≤ H c x a u :=
  sum_nonneg fun _ _ => pos ..

theorem H_eq (c : ℤ) (x : ℝ) (a u : R5 s) :
    H c x a u = PairGrid.affine a.val s c (x+u.val) := by
  refine sum_congr rfl fun v _ => ?_
  rw [add_comm,phi_add,show a*(v:R5 s) = ↑(a.val*v) by simp,phi_cast]

theorem ft_H (c : ℤ) (x : ℝ) (a ξ : R5 s) :
    ft (H c x a) ξ =
      ft (phi s x) ξ * ∑ v ∈ fiber s c, char5 (-((a*(v:R5 s))*ξ)) := by
  rw [mul_sum]
  simp_rw [← ft_shift]
  simp only [ft,H,Complex.ofReal_sum,sum_mul,← sum_div]
  rw [sum_comm]

theorem filter_H (c : ℤ) (a ξ : R5 s) :
    ‖∑ v ∈ fiber s c, char5 (-((a*(v:R5 s))*ξ))‖ ≤ phi s 0 (2^s*ξ*a) := by
  let b := ξ*a
  let n := 2^s*b.val
  have hc : (n:R5 s) = 2^s*ξ*a := by simp [n,b,mul_assoc]
  have he (v : ℕ) : char5 (-((a*(v:R5 s))*ξ)) = conj (e ((n:ℝ)*v/10^s)) := by
    rw [show (a*(v:R5 s))*ξ = ↑(b.val*v) by simp [b]; ring,← char_conj,char_nat,Nat.cast_mul]
    congr 2
    unfold n
    push_cast
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
    field_simp
  simp_rw [he]
  rw [← map_sum,Complex.norm_conj,← hc,phi_cast,zero_add]
  have hf : (2:ℂ)^s * (∑ w ∈ fiber s c, e ((n:ℝ)*w/10^s)) =
      ∑ v ∈ range (2^s), e (-(c:ℝ)*v/2^s) * digitProduct s ((n+5^s*v)/10^s) := by
    simp only [fiber,sum_filter,digitProduct,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have h := orthogonal (N := 2^s) (by positivity) ((w:ℤ)-c)
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at h
    calc
      _ = e ((n:ℝ)*w/10^s) * dirichlet (2^s) (((w:ℤ)-c:ℤ) / ((2:ℝ)^s)) := by
        rw [h]; split <;> simp [mul_comm]
      _ = _ := by
        rw [dirichlet,mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [← e_add,← e_add]
        congr 1
        push_cast
        rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
        field_simp
        ring
  rw [liftAbs,le_div_iff₀ (by positivity),mul_comm]
  simpa [norm_mul] using (congrArg norm hf).le.trans (norm_sum_le _ _)

end
end CountingV3.Slope
