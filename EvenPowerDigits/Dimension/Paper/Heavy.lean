module

public import EvenPowerDigits.Dimension.Paper.Light

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

/-- A weighted average larger than the total light weight plus x is
witnessed on the complementary set. -/
theorem select_heavy {ι : Type*} [Fintype ι] {w g : ι → ℝ} (B : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hg : ∀ i, g i ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (h : ∑ i ∈ B, w i + x < ∑ i, w i * g i) : ∃ i ∉ B, x ≤ g i := by
  by_contra! hh
  have he (i : ι) : w i * g i ≤ (if i ∈ B then w i else 0) + w i * x := by
    split
    · exact (mul_le_of_le_one_right (hw i) (hg i)).trans
        (le_add_of_nonneg_right (mul_nonneg (hw i) hx))
    · rename_i hi
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (hh i hi).le (hw i)
  apply h.not_ge
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,hs,one_mul,← sum_filter]
  simp

variable (S : System) {q : ℕ} {δ : ℝ}

theorem heavy_ball (hq : 2 ≤ q) (hη : 0 < η S hq) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ i ∉ light S hq n,
      (S.p:ℝ)^(-δ*(extraDepth S*n:ℕ)) ≤ ratio S n (extraDepth S*n) q i := by
  have hq' := sub_pos.mpr (order_gt hq)
  have hd : (0:ℝ) < extraDepth S := by exact_mod_cast extra_pos S
  let a := min (δ/2) (((q:ℝ)-1)*η S hq/(16*extraDepth S))
  have ha : 0 < a := by unfold a;positivity
  have h₁ : 2*a ≤ δ := by linarith [show a ≤ δ/2 from min_le_left _ _]
  have h₂ : a*(16*extraDepth S) ≤ ((q:ℝ)-1)*η S hq :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [average_lower S hq ha,light_decay S hq hη,
    (depth_mono (extra_pos S)).eventually (absorb_const S.prime_gt ha 2)] with n hb hl hh
  have hp := zero_lt_one.trans S.prime_gt
  refine select_heavy _ (prob_nonneg S n q) (prob_total S n q)
    (fun i => (ratio_bounds S n _ q hq i).2) (by positivity) ?_
  let M := extraDepth S*n
  have hu : ∑ i ∈ light S hq n, prob S n q i ≤ (S.p:ℝ)^(-2*a*M) := by
    refine hl.trans (rpow_le_rpow_of_exponent_le S.prime_gt.le ?_)
    unfold M
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]
  have hv : (S.p:ℝ)^(-δ*M) ≤ (S.p:ℝ)^(-2*a*M) :=
    rpow_le_rpow_of_exponent_le S.prime_gt.le (mul_le_mul_of_nonneg_right
      (by linarith only [h₁]) (Nat.cast_nonneg _))
  refine (add_le_add hu hv).trans_lt (lt_of_lt_of_le ?_ hb)
  rw [← two_mul]
  refine (mul_lt_mul_of_pos_right hh (rpow_pos_of_pos hp _)).trans_eq ?_
  rw [← rpow_add hp]
  exact congrArg (fun x : ℝ => (S.p:ℝ)^x) (by unfold M;ring)

/-- Convolution with the uniform probability on B. -/
def smooth {G : Type*} [AddCommGroup G] (B : Finset G) (f : G → ℝ) (z : G) :=
  convolution B f z / B.card

def powerSum {G : Type*} [Fintype G] (q : ℕ) (f : G → ℝ) := ∑ z, f z ^ q

def normQ {G : Type*} [Fintype G] (q : ℕ) (f : G → ℝ) :=
  powerSum q f ^ (1 / (q:ℝ))

/-- The subexponential convolution bound in qth powers. -/
theorem convolution_ball (hq : 2 ≤ q) (hη : 0 < η S hq) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let M := extraDepth S*n
      ∃ B : Finset (Level S.p M), B.Nonempty ∧
        (S.p:ℝ)^(gain S hq*M) ≤ B.card ∧
        (S.p:ℝ)^(-δ*M) * S.moment q M ≤ powerSum q (smooth B (tail S n M)) := by
  filter_upwards [heavy_ball S hq hη hδ] with n hn
  obtain ⟨i,hi,he⟩ := hn
  have hc := heavy_prefixes S hq n i hi
  have hp := zero_lt_one.trans S.prime_gt
  refine ⟨shifts S n _ i,card_pos.mp (Nat.cast_pos.mp ((rpow_pos_of_pos hp _).trans_le hc)),hc,?_⟩
  unfold ratio at he
  rw [le_div_iff₀ (S.moment_pos _ _)] at he
  simp_rw [conditional_eq S n _ (depths S n) i] at he
  exact he

theorem norm_convolution_ball (hq : 2 ≤ q) (hη : 0 < η S hq) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let M := extraDepth S*n
      ∃ B : Finset (Level S.p M), B.Nonempty ∧ (S.p:ℝ)^(gain S hq*M) ≤ B.card ∧
        (S.p:ℝ)^(-δ*M) * normQ q (tail S n M) ≤ normQ q (smooth B (tail S n M)) := by
  have hq' := zero_lt_one.trans (order_gt hq)
  filter_upwards [convolution_ball S hq hη (mul_pos hδ hq')] with n hn
  obtain ⟨B,hB,hb,hh⟩ := hn
  refine ⟨B,hB,hb,?_⟩
  have hp := zero_lt_one.trans S.prime_gt
  have ht := S.moment_pos q (extraDepth S*n)
  refine le_trans ?_ (rpow_le_rpow (mul_nonneg (by positivity) ht.le) hh
    (by positivity : 0 ≤ 1/(q:ℝ)))
  rw [mul_rpow (by positivity) ht.le,← rpow_mul hp.le]
  unfold normQ
  rw [show -(δ*q)*(extraDepth S*n:ℕ)*(1/(q:ℝ)) = -δ*(extraDepth S*n:ℕ) by field_simp]
  exact le_of_eq (by rw [← tail_moment S n q];rfl)

end
end EvenPowerDigits.Dim.Paper
