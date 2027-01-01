module

public import CountingV3.Variation

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Parseval and translation rules with normalized forward coefficients. -/
variable {s : ℕ}

def char5 (a : R5 s) := chi s a.val
def ft (f : R5 s → ℝ) (ξ : R5 s) :=
  (∑ a, (f a:ℂ) * char5 (a*ξ)) / (5:ℂ)^s

theorem char_cast (s : ℕ) (n : ℤ) : char5 (n:R5 s) = chi s n := by
  apply chi_congr
  rw [← int_cast,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem char_nat (s : ℕ) (n : ℕ) : char5 (n:R5 s) = e (n/(5:ℝ)^s) := by
  rw [← Int.cast_natCast,char_cast,chi,Int.cast_natCast]

theorem char_add (a b : R5 s) : char5 (a+b) = char5 a * char5 b := by
  rw [char5,char5,char5,← chi_add]
  apply chi_congr
  rw [← int_cast,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
  simp

theorem char_conj (a : R5 s) : conj (char5 a) = char5 (-a) := by
  rw [char5,chi_conj,← char_cast,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem char_norm (a : R5 s) : ‖char5 a‖ = 1 := norm_e _

theorem char_sum (a : R5 s) :
    ∑ ξ, char5 (a * ξ) = if a = 0 then (5:ℂ)^s else 0 := by
  have he : (↑(5^s:ℕ):ℤ) ∣ (a.val:ℤ) ↔ a = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val]
  have h := orthogonal (N := 5^s) (by positivity) (a.val:ℤ)
  simp only [he,dirichlet] at h
  push_cast at h
  rw [← h]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ ?_
  · intro j hj
    exact ⟨j,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩
  · intro i _
    rw [show a*i = ↑(a.val*i.val) by simp,char_nat,Nat.cast_mul]
    congr 1
    ring

theorem energy (f : R5 s → ℝ) : ∑ ξ, ‖ft f ξ‖^2 = av (fun a => (f a)^2) := by
  let g (a ξ : R5 s) := (f a:ℂ) * char5 (a*ξ)
  have he (ξ) : ‖ft f ξ‖^2 = ‖∑ a, g a ξ‖^2 / ((5:ℝ)^s)^2 := by
    rw [ft,norm_div,div_pow,norm_pow,Complex.norm_ofNat]
  simp_rw [he]
  rw [← sum_div,av,div_eq_div_iff (by positivity) (by positivity),sq,← mul_assoc,
    mul_left_inj' (by positivity)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  conv => rhs; simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have hh (a b : R5 s) : ∑ ξ, g a ξ * conj (g b ξ) =
      (f a:ℂ)*f b * (if a=b then (5:ℂ)^s else 0) := by
    simp only [g,map_mul,Complex.conj_ofReal,char_conj]
    have hc := char_sum (a-b)
    simp only [sub_eq_zero] at hc
    rw [← hc,mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [sub_mul,sub_eq_add_neg,char_add]
    ring
  simp_rw [hh]
  simp [sq]

theorem ft_shift (f : R5 s → ℝ) (b ξ : R5 s) :
    ft (fun a => f (b+a)) ξ = ft f ξ * char5 (-(b*ξ)) := by
  rw [ft,ft,div_mul_eq_mul_div,sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft b) (fun a => (f a:ℂ)*char5 (a*ξ)*char5 (-(b*ξ)))]
  refine sum_congr rfl fun a _ => ?_
  change _ = (f (b+a):ℂ)*char5 ((b+a)*ξ)*_
  rw [mul_assoc,← char_add,add_mul,add_right_comm,add_neg_cancel,zero_add]

theorem ft_sub (f g : R5 s → ℝ) (ξ : R5 s) :
    ft (fun a => f a - g a) ξ = ft f ξ - ft g ξ := by
  simp only [ft,Complex.ofReal_sub,sub_mul,sum_sub_distrib,sub_div]

end
end CountingV3.Slope
