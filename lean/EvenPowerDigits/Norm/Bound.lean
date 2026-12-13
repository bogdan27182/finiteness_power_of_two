import EvenPowerDigits.Norm.Global

namespace EvenPowerDigits.Norms

noncomputable section

open Finset Moment
open scoped Pointwise Classical

variable {d m : ℕ} {ρ Λ A K : ℝ}

theorem four_arithmetic {g : ℝ} (hρ : ρ = 2.500012 * g^4)
    (hK : 0 < K) {r k : ℕ} (hk : k ≤ r) (n d : ℕ) :
    ((5/2:ℝ)^(n+k))^4 * (3*(K*2.500012^r)^3*(A*Λ^n)^4*(fourthConstant d*ρ^k)) ≤
      (3*K^3*A^4*fourthConstant d) * (2.500012^(r+(n+k)) * Λ^n * g^k)^4 := by
  have hd := fourthConstant_pos d
  rw [hρ,mul_pow (2.500012:ℝ)]
  calc
    _ ≤ (2.500012^(n+k))^4 * (3*(K*2.500012^r)^3*(A*Λ^n)^4*
        (fourthConstant d * (2.500012^r * (g^4)^k))) := by
      gcongr <;> norm_num
    _ = _ := by
      rw [pow_add _ r (n+k),← pow_mul g,mul_comm 4 k,pow_mul]
      ring

theorem quadratic_step (p : Witness d m ρ)
    (hΛ : 0 ≤ Λ) (hA : 0 < A) (ha : ∀ n, Hmax n 0 ≤ A * Λ^n)
    (hK : 0 < K) (hK' : ∀ j u, (f j u : ℝ) ≤ K * 2.500012^j)
    {r k : ℕ} (hk : k ≤ r) (hr : r ≤ k+1) (n : ℕ) (V X Y : ℤ) (hx : ¬5 ∣ X) :
    ‖quadratic (r+(n+k)) (r+k) V X Y‖ ≤
      (3*K^3*A^4*fourthConstant d)^((4:ℝ)⁻¹) * 2.500012^(r+(n+k)) * Λ^n *
        ((ρ/2.500012)^(1/4:ℝ))^k := by
  let g : ℝ := ((ρ/2.500012)^(1/4:ℝ))
  have hd := fourthConstant_pos d
  have hp := p.rate
  have hρ : ρ = 2.500012 * g^4 := by
    unfold g
    rw [show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by decide), mul_div_cancel₀ _ (by norm_num)]
  have hf : 0 ≤ (f r V:ℝ) := by rw [f_eq_card,Int.cast_natCast]; exact Nat.cast_nonneg _
  have hm := Hmax_pos n 0
  have h₄ := H₄_pos k
  have he := pow_le_pow_left₀ (norm_nonneg _) (quadratic_holder r n k V X Y hk hr hx) 4
  rw [mul_pow,mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_mul_natCast hf] at he
  rw [Nat.cast_ofNat,show (1/4:ℝ)*4 = 1 by norm_num,Real.rpow_one,
    show (3/4:ℝ)*4 = (3:ℕ) by norm_num,Real.rpow_natCast] at he
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  refine he.trans ?_
  rw [mul_assoc ((3*K^3*A^4*fourthConstant d)^((4:ℝ)⁻¹) * _),
    mul_assoc ((3*K^3*A^4*fourthConstant d)^((4:ℝ)⁻¹)),
    mul_pow ((3*K^3*A^4*fourthConstant d)^((4:ℝ)⁻¹)),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 3*K^3*A^4*fourthConstant d),
    Nat.cast_ofNat,inv_mul_cancel₀ (by norm_num),Real.rpow_one,← mul_assoc (2.500012^_)]
  refine le_trans ?_ (four_arithmetic (Λ := Λ) (A := A) hρ hK hk n d)
  gcongr
  · exact hK' _ _
  · exact ha _
  exact global_fourth_pow p _

theorem quadratic_of_norms (p : Witness d m ρ)
    (hΛ : 0 ≤ Λ) (hA : 0 < A) (ha : ∀ n, Hmax n 0 ≤ A * Λ^n)
    (hK : 0 < K) (hK' : ∀ j u, (f j u : ℝ) ≤ K * 2.500012^j) :
    QuadraticWith Λ ((ρ/2.500012)^(1/4:ℝ)) ((3*K^3*A^4*fourthConstant d)^((4:ℝ)⁻¹)) := by
  intro w q _ hqw V X Y hx
  let k := q/2
  let r := q-k
  let n := w-q
  have hk : k ≤ r := by unfold r k; omega
  have hr : r ≤ k+1 := by unfold r k; omega
  have he := quadratic_step p hΛ hA ha hK hK' hk hr n V X Y hx
  rw [show r+(n+k) = w by unfold r k n; omega,show r+k = q by unfold r k; omega] at he
  exact he

theorem elementary_of_vector (p : Witness d m ρ) (hK : 0 < K)
    (hK' : ∀ j u, (f j u : ℝ) ≤ K * 2.500012^j) :
    QuadraticBound ((ρ/2.500012)^(1/4:ℝ)) := by
  have hd := fourthConstant_pos d
  exact ⟨_,by positivity,quadratic_of_norms p (by norm_num) (A := 1) (by norm_num)
    (fun n => by simpa using max_elementary n 0) hK hK'⟩

theorem sharp_of_vectors {d' m' : ℕ} (p : Witness d m ρ) (q : MaxWitness d' m' Λ)
    (hK : 0 < K) (hK' : ∀ j u, (f j u : ℝ) ≤ K * 2.500012^j) :
    QuadraticAt Λ ((ρ/2.500012)^(1/4:ℝ)) := by
  have hd := fourthConstant_pos d
  have hc := constant_pos d'
  exact ⟨_,by positivity,quadratic_of_norms p (zero_le_one.trans q.rate) hc
    (fun n => global_max q n 0 ⟨le_rfl,zero_le_one⟩) hK hK'⟩

end
end EvenPowerDigits.Norms
