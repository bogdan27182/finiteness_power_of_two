module

public import CountingV3.ShiftMax

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Average over the final k digits. Frequencies divisible by 5^k
are annihilated in the difference. -/
variable {i j k s : ℕ}

def inc (s : ℕ) (u : R5 k) : R5 s := 10^(s-k) * u.val
def P (k : ℕ) (f : R5 s → ℝ) (a : R5 s) :=
  av (fun u : R5 k => f (inc s u + a))
def high (k : ℕ) (f : R5 s → ℝ) (a : R5 s) := f a - P k f a

theorem inc_nat (h : k ≤ s) (a : ℕ) :
    inc s (a:R5 k) = (10:R5 s)^(s-k) * a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [inc,Nat.add_sub_cancel]
  exact scale_eq (ZMod.natCast_zmod_val (a:R5 k))

theorem inc_add (h : k ≤ s) (a b : R5 k) : inc s (a+b) = inc s a + inc s b := by
  conv => lhs; rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b,← Nat.cast_add,inc_nat h]
  rw [Nat.cast_add,mul_add]; rfl

theorem inc_mul (h : k ≤ s) (u : R5 k) (v : ℕ) :
    inc s (u * (v:R5 k)) = inc s u * v := by
  conv => lhs; rw [← ZMod.natCast_zmod_val u,← Nat.cast_mul,inc_nat h]
  rw [Nat.cast_mul,← mul_assoc]; rfl

theorem inc_join (hk : k ≤ j) (a : R5 i) (b : R5 j) (u : R5 k) :
    inc (i+j) u + join a b = join a (inc j u + b) := by
  have he : (↑(10^(j-k)*u.val+b.val:ℕ):R5 j) = inc j u + b := by
    simp [inc]
  have h₀ := scale_eq (i := i) (j := j) (y := (inc j u + b).val)
    (he.trans (ZMod.natCast_zmod_val _).symm)
  simp only [join,inc,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₀ ⊢
  rw [Nat.add_sub_assoc hk,pow_add (10:R5 (i+j)),← h₀]
  ring

theorem join_add (a : R5 i) (b u : R5 j) : inc (i+j) u + join a b = join a (u+b) := by
  simpa only [inc,Nat.sub_self,pow_zero,one_mul,ZMod.natCast_zmod_val] using
    inc_join le_rfl a b u

theorem P_join (f : R5 (i+j) → ℝ) (a : R5 i) (b : R5 j) :
    P j f (join a b) = av (fun u : R5 j => f (join a u)) := by
  simp_rw [P,join_add]
  exact av_perm (Equiv.addRight b) (fun u => f (join a u))

theorem P_slope (h : k ≤ s) (f : R5 s → ℝ) (v : ℕ) (hv : ¬5 ∣ v) (a : R5 s) :
    P k (fun x : R5 s => f (x*v)) a = P k f (a*v) := by
  simp_rw [P,add_mul,← inc_mul h]
  exact av_perm (Units.mulRight (unit_nat k hv).unit) (fun u : R5 k => f (inc s u+a*v))

theorem ft_high (f : R5 s → ℝ) (ξ : R5 s) :
    ft (high k f) ξ = ft f ξ *
      (1 - (∑ u : R5 k, char5 (-(inc s u*ξ))) / (5:ℂ)^k) := by
  have he : ft (P k f) ξ = (∑ u : R5 k, ft (fun a => f (inc s u+a)) ξ)/(5:ℂ)^k := by
    simp only [ft,P,av,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
      Complex.ofReal_ofNat,div_mul_eq_mul_div,← sum_div,sum_mul]
    rw [sum_comm,div_div,div_div,mul_comm]
  unfold high
  rw [ft_sub,he]
  simp_rw [ft_shift,← mul_sum]
  ring

theorem ft_bound (hk : k ≤ s) (f : R5 s → ℝ) (ξ : R5 s) :
    ‖ft (high k f) ξ‖ ≤ if 5^k ∣ ξ.val then 0 else 2 * ‖ft f ξ‖ := by
  rw [ft_high,norm_mul]
  split
  · rename_i h
    have hz (u : R5 k) : inc s u * ξ = 0 := by
      conv => lhs; rw [← ZMod.natCast_zmod_val ξ,← inc_mul hk]
      rw [show (ξ.val:R5 k) = 0 from (ZMod.natCast_eq_zero_iff ..).mpr h,mul_zero]
      simp [inc]
    simp [hz,char5,chi,ZMod.card]
  have hu : ‖(∑ u : R5 k, char5 (-(inc s u*ξ))) / (5:ℂ)^k‖ ≤ 1 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_one (by positivity)]
    exact (norm_sum_le _ _).trans (by simp [char_norm,ZMod.card])
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (by rw [norm_one]; linarith)) (norm_nonneg _)

end
end CountingV3.Slope
