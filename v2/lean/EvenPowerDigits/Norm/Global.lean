import EvenPowerDigits.Norm.Iterates
import EvenPowerDigits.Norm.Holder

namespace EvenPowerDigits.Norms

noncomputable section

open Finset Moment
open scoped Pointwise Classical

variable {d m : ℕ} {ρ Λ : ℝ}

/-- The fixed depth enters only the constant. -/
def constant (d : ℕ) := (6/5:ℝ)^(d+1)*4294967296

theorem constant_pos (d : ℕ) : 0 < constant d := by unfold constant; positivity

theorem early {j : ℕ} (hj : j ≤ d+1) (a : ℤ) (t : ℝ) :
    H j a t ≤ constant d :=
  (H_elementary j a t).trans ((pow_le_pow_right₀ (by norm_num) hj).trans
    (le_mul_of_one_le_right (by positivity) (by norm_num)))

theorem global_max (p : MaxWitness d m Λ) (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Hmax j t ≤ constant d * Λ^j := by
  refine sup'_le _ _ (fun x _ => ?_)
  rcases le_total j (d+1) with hj|hj
  · exact (early hj _ _).trans (le_mul_of_one_le_right (constant_pos _).le (one_le_pow₀ p.rate))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨i,hi,ht'⟩ := locate p.size ht
  let a := fun x : ℕ => (x:ℤ)
  have he := (H_le_P ht' (bucket_congr a (d+1) x) k).trans
    (Emax_iterate p k i hi _ (bucket_lt _ _ _))
  have hl := p.rate
  refine he.trans ?_
  rw [constant,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (Nat.le_add_left k _)) (by positivity))
    (p.upper _ hi _ (bucket_lt _ _ _)) (zero_le_one.trans (p.lower _ hi _ (bucket_lt _ _ _)))
    (by positivity)

theorem family_global (p : Witness d m ρ) (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ y ∈ range (5^j), H j y t ^ 4 ≤ (5:ℝ)^(d+1) * (constant d)^4 * ρ^j := by
  have hρ := p.rate
  rcases le_total j (d+1) with hj|hj
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ))
    refine le_trans (sum_le_sum (g := fun _ => (constant d)^4)
      (fun x _ => pow_le_pow_left₀ (H_pos _ _ _).le (early hj _ _) _)) ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨i,hi,ht'⟩ := locate p.size ht
  let a := fun x : ℕ => (x:ℤ)
  have hm : Repetitions 1 (d+1+k) (range (5^(d+1+k))) a := by
    rw [show a = liftAt 0 0 from funext (fun x => by simp [a,liftAt])]
    simpa using no_repetition 0 (d+1+k) 0
  have hf : ∀ x ∈ range (5^(d+1+k)), bucket a (d+1) x ∈ range (5^(d+1)) :=
    fun x _ => mem_range.mpr (bucket_lt _ _ _)
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _r ∈ range (5^(d+1)), (constant d)^4 * ρ^k := by
      refine sum_le_sum fun r hr => ?_
      have hr' := mem_range.mp hr
      have hh := family_le (r := r) ht' (hm.subset (filter_subset (fun x =>
        bucket a (d+1) x = r) _)) (fun x hx => by
          rw [← (mem_filter.mp hx).2]
          exact bucket_congr _ _ _)
      rw [one_mul] at hh
      have he := (E₄_iterate p k i hi r hr').trans
        (mul_le_mul_of_nonneg_left (p.upper _ hi _ hr') (by positivity))
      refine hh.trans ((pow_le_pow_left₀ (E_pos hi _ _ _).le he 4).trans_eq ?_)
      rw [constant,mul_right_comm,mul_pow,← pow_mul (ρ^((4:ℝ)⁻¹)),mul_comm k, pow_mul,
        ← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
        inv_mul_cancel₀ (by norm_num),Real.rpow_one]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (Nat.le_add_left _ _))
        (by positivity)

def fourthConstant (d : ℕ) := (5:ℝ)^(d+1)*(constant d)^4

theorem fourthConstant_pos (d : ℕ) : 0 < fourthConstant d := by
  have := constant_pos d
  unfold fourthConstant
  positivity

theorem global_fourth (p : Witness d m ρ) (j : ℕ) :
    H₄ j ≤ (fourthConstant d)^((4:ℝ)⁻¹) * ρ^((j:ℝ)/4) := by
  have hD := fourthConstant_pos d
  have hρ := p.rate
  apply H₄_le (by positivity)
  intro t ht
  rw [mul_pow,← Real.rpow_mul_natCast hD.le,Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num),Real.rpow_one,← Real.rpow_mul_natCast (by positivity),
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  exact family_global p j t ht

theorem global_fourth_pow (p : Witness d m ρ) (j : ℕ) :
    H₄ j ^ 4 ≤ fourthConstant d * ρ^j := by
  have hD := fourthConstant_pos d
  have hρ := p.rate
  have he := pow_le_pow_left₀ (H₄_pos j).le (global_fourth p j) 4
  rwa [mul_pow,← Real.rpow_mul_natCast hD.le,Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num),Real.rpow_one,← Real.rpow_mul_natCast (by positivity),
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast] at he

theorem max_elementary (j : ℕ) (t : ℝ) : Hmax j t ≤ (6/5)^j :=
  sup'_le _ _ (fun _ _ => H_elementary _ _ _)

end
end EvenPowerDigits.Norms
