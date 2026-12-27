import EvenPowerDigits.Dimension.Moments
import EvenPowerDigits.Dimension.Flattening

/-! Exponential decay of a high moment on convolution with a large
set of distinct shifts. The step size of the logarithmic partition is
proportional to the depth. Its number of levels is fixed. -/

namespace EvenPowerDigits.Dim

open Finset Filter Real

variable {P : ℕ} [NeZero P] {W : (t : ℕ) → Level P t → ℝ} {ν η ε δ : ℝ} {q : ℕ}

theorem convolution_decay (hf : ∀ t z, 0 ≤ W t z)
    (hu : ∀ᶠ m : ℕ in atTop, ∀ z, W m z ≤ exp ((ν+1)*m))
    (hδ : 0 < δ)
    (he : ∀ᶠ m : ℕ in atTop, ∀ A B : Finset (Level P m), A.Nonempty → B.Nonempty →
      (∀ a ∈ A, exp ((ν-ε)*m) ≤ W m a) → 2*η*m ≤ log B.card →
      energy A B < exp (-δ*m) * A.card * B.card^2)
    (hq : 2 ≤ q) (hq' : log P + δ ≤ q*ε)
    (hQ : ∀ m : ℕ, exp (q*ν*m) ≤ ∑ z, W m z ^ q) :
    ∀ᶠ m : ℕ in atTop, ∀ B : Finset (Level P m), B.Nonempty → 2*η*m ≤ log B.card →
      ∑ z, (convolution B (W m) z)^q ≤ exp (-(δ/4)*m) * B.card^q * ∑ z, W m z ^ q := by
  let τ := (δ/2) / q
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt ((ε+1)/τ)
  have hl' : ε + 1 < l*τ := (div_lt_iff₀ ht).mp hl
  have hτ : (q:ℝ)*τ = δ/2 := mul_div_cancel₀ _ hq₀.ne'
  filter_upwards [hu,he,eventually_linear (show 0 < δ/4 by positivity)
    (log (((l+1:ℕ):ℝ)^q))] with m hm hE hL
  intro B hB hb
  let a := fun i : ℕ => exp ((ν-ε + i*τ)*m)
  have hlo (z) : W m z ≤ a l := by
    refine (hm z).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    linarith
  have h₀ : Fintype.card (Level P m) * (a 0)^q ≤ exp (-(δ/2)*m) * ∑ z, W m z ^ q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ m) (exp_pos _).le)
    have hP : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [ZMod.card,Nat.cast_pow, show (P:ℝ)^m = exp (m * log P) by
      rw [exp_nat_mul,exp_log hP]]
    unfold a
    rw [Nat.cast_zero,zero_mul,add_zero,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg m),
      mul_nonneg hδ.le (Nat.cast_nonneg m)]
  have he' (i : ℕ) : let A := superlevel (W m) (a i)
      energy A B ≤ exp (-δ*m) * A.card * B.card^2 := by
    intro A
    rcases A.eq_empty_or_nonempty with h|h
    · simp [h,energy,overlap]
    exact (hE A B h hB (fun x hx =>
      le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (show 0 ≤ (i:ℝ)*τ by positivity)) (by positivity)))
        (mem_filter.mp hx).2) hb).le
  have hr (i : ℕ) : (a (i+1))^q * exp (-δ*m) ≤ exp (-(δ/2)*m) * (a i)^q := by
    unfold a
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith only [congrArg (fun x : ℝ => x*m) hτ]
  refine (convolution_le hq B _ (hf m) a (fun i => (exp_pos _).le) l hlo
    (exp_pos _).le h₀ hr he').trans ?_
  have h₁ : ((l+1:ℕ):ℝ)^q ≤ exp (δ/4 * m) := (Real.log_le_iff_le_exp
    (by positivity)).mp hL.le
  refine (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by positivity)
    (sum_nonneg fun z _ => pow_nonneg (hf _ z) q))).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc,← exp_add,show δ/4 * m + -(δ/2) * m = -(δ/4)*m by ring]

end EvenPowerDigits.Dim
