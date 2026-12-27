module

public import EvenPowerDigits.Dimension.Paper.Tail
public import EvenPowerDigits.Dimension.Paper.Products

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) {ε : ℝ} {M s L L₀ m t u : ℕ} {l : ℕ → ℕ} {J : Finset ℕ}

/-- The two costs used on a gap. The surcharge for a short interval can
be counted at most m times. -/
def loss (ε : ℝ) (s L₀ t u : ℕ) :=
  -(S.σ-ε)*((u:ℝ)-t) + S.e + if u < t+s then ((L₀:ℝ)+S.e) else 0

def Decay (ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ t ≥ L₀, S.maxMass t ≤ (S.p:ℝ)^(-(S.σ-ε)*t)

theorem rounding (t : ℕ) :
    t ≤ S.e*(t ⌈/⌉ S.e) ∧ S.e*(t ⌈/⌉ S.e) ≤ t + S.e := by
  refine ⟨(ceilDiv_le_iff_le_mul S.exponent).mp le_rfl,?_⟩
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)

theorem gap_bound (hε : 0 < ε) (hs : L₀+S.e ≤ s) (hd : Decay S ε L₀)
    (n : ℕ) (h : t ≤ u) (x : Level S.p u) :
    tail S n u x ≤ tail S n t (proj t x) * (S.p:ℝ)^loss S ε s L₀ t u := by
  have hc : S.σ-ε ≤ 1 :=
    (sub_le_self _ hε.le).trans (S.σ_le_star.trans (min_le_left _ _))
  have hm := tail_nonneg S n t (proj t x)
  rcases le_or_gt (t+(L₀+S.e)) u with hu|hu
  · let d := u - S.e * (t ⌈/⌉ S.e)
    obtain ⟨hr,hr'⟩ := rounding S t
    have hl : L₀ ≤ d := by unfold d;omega
    refine (tail_bound S n h x).trans (mul_le_mul_of_nonneg_left ((hd d hl).trans
      (rpow_le_rpow_of_exponent_le S.prime_gt.le ?_)) hm)
    have h₁ : 0 ≤ (u:ℝ)-t-d := by
      rw [sub_nonneg,le_sub_iff_add_le]
      exact_mod_cast (show d+t ≤ u by unfold d;omega)
    have h₂ : (u:ℝ)-t-d ≤ S.e := by
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast (show u ≤ S.e+d+t by unfold d;omega)
    unfold loss
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
    nlinarith
  refine (tail_mono S n h x).trans (le_mul_of_one_le_right hm
    (one_le_rpow S.prime_gt.le ?_))
  have h₁ : (0:ℝ) ≤ u - (t:ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
  have h₂ : (u:ℝ) < t + ((L₀:ℝ)+S.e) := by exact_mod_cast hu
  unfold loss
  rw [if_pos (show u < t+s by omega)]
  nlinarith [Nat.cast_nonneg (α := ℝ) S.e]

theorem gaps_total (h : Partition M s J L l) (ha : ∀ i ≤ L, l i ∈ cuts m s J)
    (hc : 2*J.card ≤ m) (hm : m*s = M) (hL : L ≤ 2*m)
    (hε : 0 < ε) (hs : (L₀:ℝ)+4*S.e ≤ ε*s) :
    (∏ i ∈ gaps L l J, (S.p:ℝ)^loss S ε s L₀ (l i) (l (i+1))) ≤
      (S.p:ℝ)^(-S.σ*((M:ℝ)-s*J.card)+2*ε*M) := by
  have hp := S.prime_gt
  rw [← rpow_sum_of_pos (zero_lt_one.trans hp)]
  refine rpow_le_rpow_of_exponent_le hp.le ?_
  have h₁ : ((gaps L l J).card:ℝ) ≤ 2*m := by
    exact_mod_cast (card_filter_le _ _).trans ((card_range L).le.trans hL)
  have h₂ : (((gaps L l J).filter fun i => l (i+1) < l i+s).card:ℝ) ≤ m := by
    exact_mod_cast h.short hc ha
  have he : (m:ℝ)*s = M := by exact_mod_cast hm
  have h₃ : (2*(m:ℝ))*S.e + m*((L₀:ℝ)+S.e) ≤ ε*M := by
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg S.e)]
  simp only [loss,sum_add_distrib,← mul_sum,h.gap_length,← sum_filter,sum_const,nsmul_eq_mul]
  have h₄ := add_le_add (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg S.e))
    (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (L₀:ℝ)+S.e))
  linarith only [h₄.trans h₃,
    mul_nonneg hε.le (by positivity : 0 ≤ (s:ℝ)*J.card)]

end
end EvenPowerDigits.Dim.Paper
