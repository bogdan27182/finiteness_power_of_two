module

public import EvenPowerDigits.Dimension.Paper.Trees
public import EvenPowerDigits.Dimension.Paper.Parameters

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) {ε α : ℝ} {M s L₀ m q : ℕ} {X A H : Finset (Level S.p M)}

theorem small_weight (n : ℕ) {α : ℝ} (hα : ∀ x ∈ X, α < tail S n M x) :
    α * X.card ≤ 1 := by
  calc
    _ = ∑ _x ∈ X, α := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ X, tail S n M x := sum_le_sum fun x hx => (hα x hx).le
    _ ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => tail_nonneg S n M x)).trans_eq (tail_total S n M)

theorem weight_lower (hq : 2 ≤ q) (hε : 0 < ε) (hα : 0 < α)
    (hs : α * X.card ≤ 1)
    (hl : (S.p:ℝ)^(-(S.τ (order_gt hq)+4*ε)*M) ≤ α^q * X.card) :
    (S.p:ℝ)^(-(Dq S hq+4*ε)*M) ≤ α := by
  have hp := zero_lt_one.trans S.prime_gt
  have he : α^q * X.card ≤ α^(q-1) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ q),pow_succ]
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hs
  apply le_of_pow_le_pow_left₀ (show q-1 ≠ 0 by omega) hα.le
  refine le_trans ?_ (hl.trans he)
  rw [← rpow_mul_natCast hp.le,Nat.cast_sub (by omega),Nat.cast_one]
  refine rpow_le_rpow_of_exponent_le S.prime_gt.le ?_
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [← Dq_eq S hq]
  linarith only [mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ ε*M)]

theorem mass_comparison (hq : 2 ≤ q) (hM : 0 < M) (hε : 0 < ε)
    (n : ℕ) (hα : 0 < α) (ha : ∀ x ∈ X, α < tail S n M x)
    (hl : (S.p:ℝ)^(-(S.τ (order_gt hq)+4*ε)*M) ≤ α^q * X.card)
    (hu : ∃ x ∈ X,
      tail S n M x ≤ (S.p:ℝ)^(-S.σ*M-(1-S.σ)*(3/8*gain S hq*M)+5*ε*M)) :
    3/8 * gain S hq * (1-S.σ) - 9*ε ≤ Dq S hq - S.σ := by
  obtain ⟨x,hx,hx'⟩ := hu
  have hh := (weight_lower S hq hε hα (small_weight S n ha) hl).trans_lt ((ha x hx).trans_le hx')
  rw [rpow_lt_rpow_left_iff S.prime_gt] at hh
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hM : (0:ℝ) < M)
  linarith only [hh]

theorem compare_trees (hq : 2 ≤ q) (n : ℕ) (h : Scale S ε s L₀)
    (hm : m*s = M) (hM : 0 < M) (hM' : (s:ℝ) ≤ ε*M) (hε : ε ≤ gain S hq/100)
    (hQ : (S.p:ℝ)^(-(S.τ (order_gt hq)+ε)*M) ≤ S.moment q M)
    (hα : 0 < α) (ha : ∀ x ∈ A, α < tail S n M x)
    (hA : A.Nonempty) (hH : H.Nonempty)
    (hη : (S.p:ℝ)^((gain S hq-ε)*M) ≤ H.card)
    (hl : (S.p:ℝ)^(-(2*ε)*M) * S.moment q M ≤ α^q * A.card)
    (hu : ((A+S.p^s • H).card:ℝ) ≤ (S.p:ℝ)^(3*ε*M/2) * A.card) :
    3/8 * gain S hq * (1-S.σ) - 9*ε ≤ Dq S hq - S.σ := by
  obtain ⟨X,hx,hc,he⟩ := tree_leaf S n h hm hM' hε hA hH hη hu
  refine mass_comparison S hq hM h.positive n hα (fun x hh => ha x (hx hh)) ?_ he
  have hp := zero_lt_one.trans S.prime_gt
  have hh := ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans hl).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (ε*M))
  refine le_trans ?_ (hh.trans_eq (by ring))
  rw [← rpow_add hp,← rpow_add hp]
  exact le_of_eq (by congr 1;ring)

end
end EvenPowerDigits.Dim.Paper
