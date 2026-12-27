module

public import EvenPowerDigits.Dimension.Paper.Scale

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) {ε η α : ℝ} {M s L L₀ m : ℕ} {l : ℕ → ℕ} {J : Finset ℕ}
    {X H A : Finset (Level S.p M)}

/-- First regularization, choice of parity and the resulting total length G. -/
theorem first_tree (h : Scale S ε s L₀) (hm : m*s = M) (hM : (s:ℝ) ≤ ε*M)
    (hε : ε ≤ η/100) (hH : H.Nonempty) (hη : (S.p:ℝ)^((η-ε)*M) ≤ H.card) :
    ∃ Y ⊆ H, Y.Nonempty ∧ (S.p:ℝ)^((η-2*ε)*M) ≤ Y.card ∧
      ∃ J : Finset ℕ, Intervals M 0 s J ∧ 2*J.card ≤ m ∧
        (∀ x ∈ J, Splits Y x) ∧ (3/8:ℝ)*η*M ≤ (s:ℝ)*J.card := by
  obtain ⟨Y,hy,hY,hc,hr⟩ := regular_blocks S.prime.two_le h.one hH
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s from h.one)
  have he : M/s = m := by rw [← hm,Nat.mul_div_cancel _ h.one]
  rw [he] at hc hr
  have hp := zero_lt_one.trans S.prime_gt
  have hp' := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  have hh : (S.p:ℝ)^((η-2*ε)*M) ≤ Y.card := by
    rw [show (η-2*ε)*M = (η-ε)*M-ε*M by ring,rpow_sub hp]
    exact (div_le_div₀ (by positivity) hη (by positivity) (h.cost₁ hm)).trans hc
  obtain ⟨J,hj,hJ,hsp,hsz⟩ := choose_starts hY h.one hm hr
  refine ⟨Y,hy,hY,hh,J,hj,hJ,hsp,?_⟩
  rw [← rpow_natCast] at hsz
  have hh' := (rpow_le_rpow_left_iff S.prime_gt).mp (hh.trans hsz)
  push_cast at hh'
  linarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg M)]

/-- Second regularization, now along the subdivision respecting J. -/
theorem second_tree (h : Scale S ε s L₀) (hm : m*s = M) (hL : L ≤ 2*m)
    (hl : Partition M s J L l) (hA : A.Nonempty) :
    ∃ X ⊆ A, X.Nonempty ∧ (A.card:ℝ) ≤ (S.p:ℝ)^(ε*M)*X.card ∧
      ∃ R, Branches X L l R := by
  have hc (i) (hi : i < L) : l i < l (i+1) ∧ l (i+1)-l i ≤ 2*s := by
    obtain ⟨h₁,h₂⟩ := hl.step i hi
    exact ⟨h₁,by omega⟩
  obtain ⟨X,hx,hX,hd,hr⟩ := regular_tree S.prime.two_le h.one hA l hc
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s from h.one)
  have hp := logb_pos (by norm_num : (1:ℝ) < 2) S.prime_gt
  exact ⟨X,hx,hX,((div_le_iff₀' (by positivity)).mp hd).trans
    (mul_le_mul_of_nonneg_right (h.cost₂ hm hL) (Nat.cast_nonneg _)),branches hr⟩

theorem upper_sum (hx : X ⊆ A) {Y : Finset (Level S.p M)} (hy : Y ⊆ H)
    (hc : (A.card:ℝ) ≤ (S.p:ℝ)^(ε*M)*X.card)
    (hu : ((A+S.p^s • H).card:ℝ) ≤ (S.p:ℝ)^(3*ε*M/2) * A.card) :
    ((X+S.p^s • Y).card:ℝ) ≤ (S.p:ℝ)^(5*ε*M/2) * X.card := by
  have hp := zero_lt_one.trans S.prime_gt
  refine (Nat.cast_le.mpr (card_le_card (add_subset_add hx (nsmul_mono hy _)))).trans
    (hu.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_))
  rw [← mul_assoc,← rpow_add hp,show 3*ε*M/2+ε*M = 5*ε*M/2 by ring]

/-- From the upper bound for repeated sums to the small leaf of A''. -/
theorem tree_leaf (n : ℕ) (h : Scale S ε s L₀) (hm : m*s = M) (hM : (s:ℝ) ≤ ε*M)
    (hε : ε ≤ η/100) (hA : A.Nonempty) (hH : H.Nonempty)
    (hη : (S.p:ℝ)^((η-ε)*M) ≤ H.card)
    (hu : ((A+S.p^s • H).card:ℝ) ≤ (S.p:ℝ)^(3*ε*M/2) * A.card) :
    ∃ X ⊆ A, (A.card:ℝ) ≤ (S.p:ℝ)^(ε*M)*X.card ∧
      ∃ x ∈ X, tail S n M x ≤ (S.p:ℝ)^(-S.σ*M-(1-S.σ)*(3/8*η*M)+5*ε*M) := by
  obtain ⟨Y,hy,hY,_,J,hj,hJ,hsp,hsz⟩ := first_tree S h hm hM hε hH hη
  obtain ⟨L,l,hL,hl,ha⟩ := partition h.one hm hj hJ
  obtain ⟨X,hx,hX,hc,R,hr⟩ := second_tree S h hm hL hl hA
  have hf := full S.prime h.one hX hY hl hr hsp (h.two hm hL) (upper_sum S hx hy hc hu)
  obtain ⟨x,hx',he⟩ := leaf S n hX hl hr h.positive h.size h.decay ha hJ hm hL h.short_cost.le hf
  have hw : 0 ≤ 1 - S.σ := sub_nonneg.mpr (S.σ_le_star.trans (min_le_left _ _))
  exact ⟨X,hx,hc,x,hx',he.trans (rpow_le_rpow_of_exponent_le S.prime_gt.le
    (by linarith only [mul_le_mul_of_nonneg_left hsz hw]))⟩

end
end EvenPowerDigits.Dim.Paper
