import EvenPowerDigits.Norm.Operators

namespace EvenPowerDigits.Norms

open Finset Moment

variable {d m : ℕ} {ρ Λ : ℝ}

theorem E₄_base (V : ℕ → ℕ → ℝ) (hv : ∀ i < m, ∀ r < 5^(d+1), 1 ≤ V i r) :
    Below d m (E₄ d 0 m) (fun i r => (6/5)^(d+1)*V i r) := by
  intro i hi r hr
  have hh : (6/5:ℝ)^(d+1) ≤ (6/5)^(d+1)*V i r :=
    le_mul_of_one_le_right (by positivity) (hv i hi r hr)
  exact le_trans (E_le hi (by positivity) (fun t _ => by
    simpa using fourth_upper (d+1) 0 r t)) hh

theorem Emax_base (V : ℕ → ℕ → ℝ) (hv : ∀ i < m, ∀ r < 5^(d+1), 1 ≤ V i r) :
    Below d m (Emax d 0 m) (fun i r => (6/5)^(d+1)*V i r) := by
  intro i hi r hr
  exact le_trans (P_le hi (fun _ _ _ _ => H_elementary _ _ _))
    (le_mul_of_one_le_right (by positivity) (hv i hi r hr))

theorem fourth_bound (p : Witness d m ρ) :
    Below d m (R₄ d m p.W p.V) (fun i r => ρ^((4:ℝ)⁻¹)*p.V i r) := by
  intro i hi r hr
  have hρ := zero_lt_one.trans_le p.rate
  have hp := zero_lt_one.trans_le (p.lower i hi r hr)
  apply (pow_le_pow_iff_left₀ R₄_nonneg (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [R₄_pow,mul_pow,← Real.rpow_mul_natCast hρ.le,Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num),Real.rpow_one]
  exact p.step i hi r hr

theorem E₄_iterate (p : Witness d m ρ) (k : ℕ) :
    Below d m (E₄ d k m)
      (fun i r => (6/5)^(d+1)*(ρ^((4:ℝ)⁻¹))^k*p.V i r) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one] using E₄_base p.V p.lower
  | succ k ih =>
    have hv : Below d m (fun _ _ => 0) (E₄ d k m) :=
      fun _ hi _ _ => (E_pos hi _ _ _).le
    have hρ := zero_lt_one.trans_le p.rate
    intro i hi r hr
    refine le_trans (E₄_step p.envelope hi d k r)
      ((R₄_mono p.envelope hv ih i hi r hr).trans ?_)
    dsimp only
    rw [R₄_mul (by positivity),pow_succ (ρ^((4:ℝ)⁻¹)) k,← mul_assoc, mul_assoc _ (ρ^((4:ℝ)⁻¹))]
    exact mul_le_mul_of_nonneg_left (fourth_bound p i hi r hr) (by positivity)

theorem Emax_iterate (p : MaxWitness d m Λ) (k : ℕ) :
    Below d m (Emax d k m) (fun i r => (6/5)^(d+1)*Λ^k*p.V i r) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one] using Emax_base p.V p.lower
  | succ k ih =>
    have hΛ := zero_lt_one.trans_le p.rate
    intro i hi r hr
    refine le_trans (Emax_step p.envelope hi d k r)
      ((Rmax_mono p.envelope ih i hi r hr).trans ?_)
    dsimp only
    rw [Rmax_mul (by positivity),pow_succ Λ k,← mul_assoc,mul_assoc _ Λ]
    exact mul_le_mul_of_nonneg_left
      (sup'_le _ _ (fun b hb => p.step i hi r hr b (mem_range.mp hb))) (by positivity)

end EvenPowerDigits.Norms
