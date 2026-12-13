import EvenPowerDigits.Explicit.Certificates

namespace EvenPowerDigits.Explicit

open Finset

/-- Extending a measured imbalance at any one depth to both exponential
bounds for every word length. -/
theorem imbalance_rates {t p q : ℕ} (hq : 0 < q) (h : imbalanceCheck t p q = true)
    (hp : (p:ℝ) / q ≤ 5) (j : ℕ) (u : ℤ) :
    1 / 10^t * (5/2 - (p:ℝ)/(2*q))^j ≤ (f j u : ℝ) ∧
    (f j u : ℝ) ≤ 10^t * (5/2 + (p:ℝ)/(2*q))^j := by
  let V := fun x => (f t x : ℝ)
  have hc := (imbalance hq h).1
  have hlo (x) : 1 ≤ V x := by
    have hh : (0:ℤ) < f t x := by exact_mod_cast (hc x).1
    unfold V
    exact_mod_cast (show (1:ℤ) ≤ f t x by omega)
  have hhi (x) : V x ≤ 10^t := by
    unfold V
    rw [f_eq_card]
    exact_mod_cast (show (fiber t x).card ≤ 10^t from
      (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _)))
  have he (k : ℕ) (hk : k ≥ t) (x : ℤ) :
      (5/2 - (p:ℝ)/(2*q)) * V x ≤ transfer k V x ∧
      transfer k V x ≤ (5/2 + (p:ℝ)/(2*q)) * V x := by
    unfold V
    rw [← transfer_f _ _ hk]
    obtain ⟨hl,hu⟩ := abs_le.mp (hc x).2
    have hh := (le_div_iff₀ (hc x).1).mp (le_sub_iff_add_le.mp hl)
    have hh' := (div_le_iff₀ (hc x).1).mp (sub_le_iff_le_add.mp hu)
    rw [show (p:ℝ)/(2*q) = p/q/2 by ring]
    constructor <;> linarith only [hh,hh']
  constructor
  · have hr : 0 ≤ 5/2 - (p:ℝ)/(2*q) := by
      rw [show (p:ℝ)/(2*q) = p/q/2 by ring]
      linarith
    let W := fun x => V x * (1 / 10^t)
    have hm (x) : W x ≤ 1 := by
      unfold W
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hhi x
    have hs (k : ℕ) (hk : k ≥ t) (x) :
        (5/2 - (p:ℝ)/(2*q)) * W x ≤ transfer k W x := by
      unfold W
      rw [transfer_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he k hk x).1 (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (hlo u))
      (pow_nonneg hr j)).trans (f_lower hr hm hs j u)
  · exact (f_upper (by positivity) hlo (fun k hk x => (he k hk x).2) j u).trans
      (mul_le_mul_of_nonneg_right (hhi u) (by positivity))

end EvenPowerDigits.Explicit
