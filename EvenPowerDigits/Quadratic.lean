module

public import EvenPowerDigits.Linear

@[expose] public section


/-! A fourth moment of the linear sums suffices for quadratic cancellation. -/

namespace EvenPowerDigits

open Finset

theorem holder_four (S : Finset ℕ) (u : ℕ → ℝ) :
    (∑ x ∈ S, u x)^4 ≤ (S.card:ℝ)^3 * ∑ x ∈ S, u x ^ 4 := by
  have h (f : ℕ → ℝ) : (∑ x ∈ S, f x)^2 ≤ (S.card:ℝ) * ∑ x ∈ S, f x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f
  calc
    _ = ((∑ x ∈ S, u x)^2)^2 := by ring
    _ ≤ ((S.card:ℝ) * ∑ x ∈ S, u x ^ 2)^2 := pow_le_pow_left₀ (sq_nonneg _) (h u) _
    _ ≤ _ := by
      have hh := h (fun x => u x ^ 2)
      simp only [← pow_mul, show 2*2=4 by decide] at hh
      rw [mul_pow, pow_succ (S.card:ℝ) 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

private theorem fourth_arith {D C g ρ Λ : ℝ} (hΛ : 0 ≤ Λ) (hd : 0 < D) (hg : 0 < g)
    (hC : 4294967296^3 * D ≤ C^4) (hρ : ρ = 2.500012 * g^4) (n k r : ℕ) (hk : k ≤ r) :
    (4294967296 * 2.500012^r)^3 * (D * ((5/2)^(n+k)*Λ^n)^4 * ρ^k) ≤
      (C * 2.500012^(r+(n+k)) * Λ^n * g^k)^4 := by
  rw [hρ,mul_pow (2.500012:ℝ)]
  calc
    _ ≤ (4294967296 * 2.500012^r)^3 *
        (D * (2.500012^(n+k)*Λ^n)^4 * (2.500012^r*(g^4)^k)) := by
      gcongr <;> norm_num
    _ = 4294967296^3 * D * (2.500012^(r+(n+k)) * Λ^n * g^k)^4 := by
      rw [pow_add _ r (n+k), ← pow_mul g, mul_comm 4 k, pow_mul]
      ring
    _ ≤ _ := by
      rw [show (C * 2.500012^(r+(n+k)) * Λ^n * g^k)^4 =
          C^4 * (2.500012^(r+(n+k)) * Λ^n * g^k)^4 by ring]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem quadratic_with_of_coset {ρ g Λ C D : ℝ} (hΛ : 0 ≤ Λ) (hg : 0 < g) (hρ : ρ = 2.500012 * g^4)
    (hw : ∀ j u, (f j u : ℝ) ≤ 4294967296 * 2.500012^j)
    (hD : 0 < D) (hc' : 0 < C) (hc4 : 4294967296^3 * D ≤ C^4)
    (h : CosetWith Λ ρ D) : QuadraticWith Λ g C := by
  intro w q _ hqw V A B hA
  let k := q/2
  let r := q-k
  let n := w-q
  have hk : k ≤ r := by unfold r k; omega
  have hr : r ≤ k+1 := by unfold r k; omega
  obtain ⟨U,hU⟩ := quadratic_le_linear hk n V A B
  have hM := h n k (fiber r V) _ U _ (linFreq_mult hk hr n V A B hA)
    (fun x _ => linFreq_coset r n k A B x)
  have hcard := hw r V
  rw [f_eq_card] at hcard
  push_cast at hcard
  have he : ‖quadratic (r+(n+k)) (r+k) V A B‖ ≤
      C * 2.500012^(r+(n+k)) * Λ^n * g^k := by
    refine hU.trans ?_
    have hpos : 0 ≤ ∑ x ∈ fiber r V, linear (n+k) (U x) (linFreq r n k A B x) 0 :=
      sum_nonneg (fun _ _ => linear_nonneg _ _ _ _)
    refine (pow_le_pow_iff_left₀ hpos (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp ?_
    exact (holder_four _ _).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 3)
      hM (sum_nonneg (fun _ _ => by positivity)) (by positivity)).trans
        (fourth_arith hΛ hD hg hc4 hρ n k r hk))
  rw [show r+(n+k) = w by unfold r n k; omega, show r+k = q by unfold r k; omega] at he
  exact he

theorem quadratic_at_of_coset {ρ g Λ : ℝ} (hΛ : 0 ≤ Λ) (hg : 0 < g) (hρ : ρ = 2.500012 * g^4)
    (hw : ∀ j u, (f j u : ℝ) ≤ 4294967296 * 2.500012^j)
    (h : CosetAt Λ ρ) : QuadraticAt Λ g := by
  obtain ⟨D,hD,h⟩ := h
  let C := max 1 (4294967296^3 * D)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := by linarith
  have hc4 : 4294967296^3 * D ≤ C^4 :=
    (le_max_right _ _).trans (le_self_pow₀ hc (by decide))
  exact ⟨C,hc',quadratic_with_of_coset hΛ hg hρ hw hD hc' hc4 h⟩

theorem quadratic_at_of_fourth {ρ Λ : ℝ} (hΛ : 0 ≤ Λ) (hρ : 0 < ρ)
    (hw : ∀ j u, (f j u : ℝ) ≤ 4294967296 * 2.500012^j)
    (h : CosetAt Λ ρ) : QuadraticAt Λ ((ρ / 2.500012) ^ (1/4:ℝ)) := by
  refine quadratic_at_of_coset hΛ (by positivity) ?_ hw h
  rw [show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (by positivity) (by decide), mul_div_cancel₀ _ (by norm_num)]

theorem quadratic_of_fourth {ρ : ℝ} (hρ : 0 < ρ)
    (hw : ∀ j u, (f j u : ℝ) ≤ 4294967296 * 2.500012^j)
    (h : CosetFourth ρ) : QuadraticBound ((ρ / 2.500012) ^ (1/4:ℝ)) :=
  quadratic_at_of_fourth (by norm_num) hρ hw h

end EvenPowerDigits
