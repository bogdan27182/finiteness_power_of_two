module

public import EvenPowerDigits.Dimension.Energy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section


/-! Convexity estimates for finite moments and a decomposition by thresholds. -/

namespace EvenPowerDigits.Dim

open Finset Real
open scoped Pointwise

variable {ι G : Type*}

theorem jensen {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i)^q ≤ (s.card:ℝ)^(q-1) * ∑ i ∈ s, (f i)^q := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h, Real.zero_rpow (show q ≠ 0 by linarith)]
  have hs := size_pos h
  have he : ∑ _i ∈ s, (s.card:ℝ)⁻¹ = 1 := by simp [hs.ne']
  have hh := (convexOn_rpow hq.le).map_sum_le (fun _ _ => by positivity) he
    (p := f) hf
  simp only [smul_eq_mul,inv_mul_eq_div,← sum_div] at hh
  rw [Real.div_rpow (sum_nonneg hf) hs.le,div_le_div_iff₀ (by positivity) hs] at hh
  rw [Real.rpow_sub_one hs.ne',div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm ((s.card:ℝ)^q)]
  exact hh

theorem jensen_nat {q : ℕ} (hq : 2 ≤ q) (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i)^q ≤ (s.card:ℝ)^(q-1) * ∑ i ∈ s, (f i)^q := by
  have hh := jensen (show (1:ℝ) < q by exact_mod_cast (show 1 < q from hq)) s f hf
  rw [show (q:ℝ)-1 = ↑(q-1:ℕ) by rw [Nat.cast_sub (by omega)]; simp] at hh
  simpa only [Real.rpow_natCast] using hh

theorem integral_of_mixture [Fintype G] {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (g : ι → G → ℝ) (hg : ∀ i ∈ s, ∀ z, 0 ≤ g i z)
    (Q : ℝ) (hQ : ∀ i ∈ s, ∑ z, g i z ^ q = Q) :
    ∑ z : G, (∑ i ∈ s, g i z)^q ≤ (s.card:ℝ)^q * Q := by
  refine (sum_le_sum fun z _ => jensen hq s (fun i => g i z) (fun i hi => hg i hi z)).trans ?_
  rw [← mul_sum,sum_comm, sum_congr rfl hQ,sum_const,nsmul_eq_mul, ← mul_assoc]
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h, Real.zero_rpow (show q ≠ 0 by linarith)]
  rw [Real.rpow_sub_one (size_pos h).ne',div_mul_cancel₀ _ (size_pos h).ne']

theorem uniform_moment [Fintype G] {q : ℕ} (hq : 2 ≤ q)
    (s : Finset ι) (g : ι → G → ℝ) (hg : ∀ i ∈ s, ∀ z, 0 ≤ g i z)
    (Q : ℝ) (hQ : ∀ i ∈ s, ∑ z, g i z ^ q ≤ Q) :
    ∑ z : G, (∑ i ∈ s, g i z)^q ≤ (s.card:ℝ)^q * Q := by
  refine (sum_le_sum fun z _ => jensen_nat hq s (fun i => g i z) (fun i hi => hg i hi z)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hQ) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]

variable [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem reprs_moment {q : ℕ} (hq : 2 ≤ q) (A B : Finset G) :
    ∑ z, reprs A B z ^ q ≤ (B.card:ℝ)^(q-2) * energy A B := by
  rw [← energy_eq A B univ (subset_univ _),mul_sum]
  apply sum_le_sum
  intro z _
  have hn : 0 ≤ reprs A B z := by unfold reprs; positivity
  calc
    _ = reprs A B z ^ (q-2) * reprs A B z ^ 2 := by rw [← pow_add,Nat.sub_add_cancel hq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (reprs_le _ _ _) _) (sq_nonneg _)

noncomputable def convolution (B : Finset G) (f : G → ℝ) (z : G) :=
  ∑ b ∈ B, f (z-b)

noncomputable def superlevel (f : G → ℝ) (x : ℝ) :=
  univ.filter fun z => x ≤ f z

omit [AddCommGroup G] [DecidableEq G] in
theorem superlevel_moment (f : G → ℝ) (hf : ∀ z, 0 ≤ f z) {x : ℝ}
    (hx : 0 ≤ x) (q : ℕ) :
    x^q * (superlevel f x).card ≤ ∑ z, (f z)^q := by
  calc
    _ = ∑ _z ∈ superlevel f x, x^q := by simp [mul_comm]
    _ ≤ ∑ z ∈ superlevel f x, (f z)^q :=
      sum_le_sum fun z hz => pow_le_pow_left₀ hx (mem_filter.mp hz).2 _
    _ ≤ _ := subset_sum_le (subset_univ _) fun z => pow_nonneg (hf z) _

/-- This needs only an upper bound at the top threshold. The sets at
successive thresholds may overlap. -/
theorem by_levels (B : Finset G) (f : G → ℝ) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (l : ℕ) (hl : ∀ x, f x ≤ a l) (z : G) :
    convolution B f z ≤ (∑ i ∈ range l, a (i+1) * reprs (superlevel f (a i)) B z) +
      a 0 * B.card := by
  have he (x : G) (k : ℕ) : f x ≤ a k →
      f x ≤ (∑ i ∈ range k, if a i ≤ f x then a (i+1) else 0) + a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      rw [sum_range_succ]
      split
      · have : 0 ≤ ∑ i ∈ range k, if a i ≤ f x then a (i+1) else 0 :=
          sum_nonneg fun i _ => by split; exact ha _; exact le_rfl
        linarith only [this,h,ha 0]
      · rw [add_zero]
        exact ih (by linarith)
  refine (sum_le_sum fun b (_ : b ∈ B) => he (z-b) l (hl _)).trans_eq ?_
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,mul_comm (B.card:ℝ)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp [reprs,superlevel]

theorem convolution_le {q : ℕ} (hq : 2 ≤ q)
    (B : Finset G) (f : G → ℝ) (hf : ∀ z, 0 ≤ f z)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (l : ℕ) (hl : ∀ x, f x ≤ a l)
    {K R : ℝ} (hR : 0 ≤ R)
    (h₀ : Fintype.card G * (a 0)^q ≤ R * ∑ z, (f z)^q)
    (hr : ∀ i, (a (i+1))^q * K ≤ R * (a i)^q)
    (he : ∀ i, let A := superlevel f (a i)
      energy A B ≤ K * A.card * B.card^2) :
    ∑ z, (convolution B f z)^q ≤ ((l+1:ℕ):ℝ)^q * (R * B.card^q * ∑ z, (f z)^q) := by
  let g : ℕ → G → ℝ := fun i z => match i with
    | 0 => a 0 * B.card
    | i+1 => a (i+1) * reprs (superlevel f (a i)) B z
  have hg (i) (_ : i ∈ range (l+1)) (z) : 0 ≤ g i z := by
    cases i with
    | zero => exact mul_nonneg (ha _) (by positivity)
    | succ i => exact mul_nonneg (ha _) (by unfold reprs; positivity)
  have hg' (z) : convolution B f z ≤ ∑ i ∈ range (l+1), g i z := by
    rw [sum_range_succ']
    exact by_levels B f a ha l hl z
  refine (sum_le_sum fun z _ => pow_le_pow_left₀ (sum_nonneg (fun _ _ => hf _))
    (hg' z) q).trans ?_
  conv_rhs => rw [← card_range (l+1)]
  apply uniform_moment hq _ g hg
  intro i _
  cases i with
  | zero =>
    simp only [g,sum_const,card_univ,nsmul_eq_mul,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h₀
      (show (0:ℝ) ≤ (B.card:ℝ)^q by positivity)]
  | succ i =>
    let A := superlevel f (a i)
    have h₁ := (reprs_moment hq A B).trans (mul_le_mul_of_nonneg_left (he i) (by positivity))
    have h₂ : (∑ z, reprs A B z ^ q) ≤ (B.card:ℝ)^q * (K * A.card) := by
      refine h₁.trans_eq ?_
      rw [show (B.card:ℝ)^q = (B.card:ℝ)^(q-2) * (B.card:ℝ)^2 by
        rw [← pow_add,Nat.sub_add_cancel hq]]
      unfold A
      ring
    change (∑ z, (a (i+1) * reprs A B z)^q) ≤ _
    simp_rw [mul_pow,← mul_sum]
    refine (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (ha _) _)).trans ?_
    have h₃ := mul_le_mul_of_nonneg_right (hr i)
      (show (0:ℝ) ≤ (B.card:ℝ)^q * A.card by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (superlevel_moment f hf (ha i) q)
      (show 0 ≤ R * (B.card:ℝ)^q by positivity)
    change R * (B.card:ℝ)^q * ((a i)^q * A.card) ≤ _ at h₄
    linarith only [h₃,h₄]

end EvenPowerDigits.Dim
