module

public import CountingV3.AffineFourier

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Section 5. A single function of the slope controls every carry and
shift in the residual, with a bound on its moment of order 7/4. -/
variable {s k : ℕ}

theorem limited (ξ : R5 s) (h : ¬5^k ∣ ξ.val) (z : R5 s) :
    (univ.filter fun a : R5 s => 2^s*ξ*a = z).card ≤ 5^k := by
  let d := Nat.gcd (5^s) ξ.val
  let n := 5^s / d
  have hn : n*d = 5^s := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn' : 0 < n := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at hn
    exact (by positivity : 0 < (5:ℕ)^s).ne hn
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp (Nat.gcd_dvd_left (5^s) ξ.val)
  have he' : e < k := by
    by_contra! hh
    exact h ((pow_dvd_pow _ hh).trans (he ▸ Nat.gcd_dvd_right _ _))
  refine le_trans (b := d) ?_ (by unfold d; rw [he]; exact Nat.pow_le_pow_right (by decide) he'.le)
  rw [← card_range d]
  apply card_le_card_of_injOn (fun a : R5 s => a.val / n)
  · intro a _
    change a.val / n ∈ range d
    rw [mem_range,Nat.div_lt_iff_lt_mul hn',mul_comm,hn]
    exact a.val_lt
  intro u hu v hv hd
  have hh := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  rw [mul_assoc,mul_assoc] at hh
  have h₀ := ((unit_nat s (by decide : ¬ 5 ∣ 2)).pow s).mul_left_cancel hh
  have hm : u.val * ξ.val ≡ v.val * ξ.val [MOD 5^s] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]
    simp only [ZMod.natCast_zmod_val]
    rwa [mul_comm u,mul_comm v]
  have h₁ : u.val % n = v.val % n := hm.cancel_right_div_gcd (by positivity)
  change u.val / n = v.val / n at hd
  apply ZMod.val_injective
  exact (Nat.mod_add_div u.val n).symm.trans (by rw [h₁,hd,Nat.mod_add_div])

theorem limited_mean (ξ : R5 s) (h : ¬5^k ∣ ξ.val) (g : R5 s → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    av (fun a => g (2^s*ξ*a)) ≤ 5^k * av g := by
  rw [av,av,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_fiberwise univ (fun a => 2^s*ξ*a),mul_sum]
  refine sum_le_sum fun z _ => ?_
  calc
    _ = ∑ _a ∈ univ.filter (fun a : R5 s => 2^s*ξ*a=z), g z :=
      sum_congr rfl fun a ha => congrArg g (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast limited ξ h z) (hg z)

def noise (k : ℕ) (A : R5 s → ℝ) (a : R5 s) :=
  ∑ ξ ∈ univ.filter (fun ξ : R5 s => ¬5^k ∣ ξ.val),
    4*A ξ^2 * (phi s 0 (2^s*ξ*a))^2

theorem noise_nn (k : ℕ) (A : R5 s → ℝ) (a : R5 s) : 0 ≤ noise k A a := by
  unfold noise; positivity

theorem noise_bound (hk : k ≤ s) {A : R5 s → ℝ} (ha : ∀ x ξ, ‖ft (phi s x) ξ‖ ≤ A ξ)
    (a : R5 s) (c : ℤ) (x : ℝ) :
    av (fun u => (high k (H c x a) u)^2) ≤ noise k A a := by
  rw [← energy,noise,sum_filter]
  refine sum_le_sum fun ξ _ => ?_
  have h := ft_bound hk (H c x a) ξ
  split
  · rename_i hξ
    rw [if_neg hξ,ft_H,norm_mul] at h
    have hh := mul_le_mul (ha x ξ) (filter_H c a ξ) (norm_nonneg _)
      ((norm_nonneg _).trans (ha x ξ))
    exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))) 2).trans (le_of_eq (by ring))
  · rename_i hξ
    rw [if_pos (not_not.mp hξ)] at h
    rw [le_antisymm h (norm_nonneg _)]
    simp

theorem noise_norm (A : R5 s → ℝ) (k : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (hh : N 3.5 (phi s 0) ≤ D) :
    N 1.75 (noise k A) ≤ (4*(∑ i, A i^2))*((5^k:ℝ)^(1/1.75:ℝ)*D^2) := by
  let S := univ.filter fun ξ : R5 s => ¬5^k ∣ ξ.val
  let B := (5^k:ℝ)^(1/1.75:ℝ)*D^2
  have he (ξ) (hξ : ξ ∈ S) : N 1.75 (fun a => phi s 0 (2^s*ξ*a)^2) ≤ B := by
    rw [N_le (by norm_num) (fun _ => sq_nonneg _) (by unfold B; positivity)]
    have h₀ (x : ℝ) (hx : 0 ≤ x) : (x^2)^((1.75):ℝ) = x^(3.5:ℝ) := by
      rw [← Real.rpow_natCast_mul hx]; norm_num
    unfold B
    simp_rw [fun a => h₀ _ (pos s 0 (2^s*ξ*a)), Real.mul_rpow (by positivity : 0 ≤ (5^k:ℝ)^(1/1.75:ℝ))
      (sq_nonneg D),one_div,Real.rpow_inv_rpow (by positivity : 0 ≤ (5:ℝ)^k) (by norm_num : (1.75:ℝ) ≠ 0), h₀ D hd]
    exact (limited_mean ξ (mem_filter.mp hξ).2 (fun a => (phi s 0 a)^(3.5:ℝ))
      (fun a => rpow_nonneg (pos ..) _)).trans (mul_le_mul_of_nonneg_left
        ((N_le (by norm_num) (pos s 0) hd).mp hh) (by positivity))
  refine (pieces (by norm_num : (1:ℝ) ≤ 1.75) S (fun ξ => 4*A ξ^2) (fun _ => by positivity)
    _ (fun _ _ => sq_nonneg _) he).trans ?_
  rw [← mul_sum,mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; positivity)) (by norm_num))
      (by unfold B; positivity)

end
end CountingV3.Slope
