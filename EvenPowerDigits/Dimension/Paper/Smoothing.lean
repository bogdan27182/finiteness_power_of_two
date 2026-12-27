module

public import EvenPowerDigits.Dimension.Paper.Heavy

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    {f : G → ℝ} {a : ℝ} {q : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem smooth_nonneg (B : Finset G) (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ smooth B f x :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (by positivity)

omit [Fintype G] [DecidableEq G] in
theorem smooth_le (hB : B.Nonempty) (hf : ∀ x, f x ≤ a) (x : G) : smooth B f x ≤ a := by
  rw [smooth,div_le_iff₀' (size_pos hB),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => hf _

omit [DecidableEq G] in
theorem smooth_total (hB : B.Nonempty) (f : G → ℝ) : ∑ x, smooth B f x = ∑ x, f x := by
  unfold smooth convolution
  rw [← sum_div,sum_comm]
  have h (b : G) : ∑ x, f (x-b) = ∑ x, f x := (Equiv.subRight b).sum_comp f
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (size_pos hB).ne']

omit [DecidableEq G] in
theorem smooth_contracts (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x) :
    powerSum q (smooth B f) ≤ powerSum q f := by
  unfold powerSum smooth convolution
  simp only [div_pow,← sum_div]
  rw [div_le_iff₀' (pow_pos (size_pos hB) _)]
  exact uniform_moment hq _ (fun b x => f (x-b)) (fun _ _ _ => hf _) _
    (fun b _ => ((Equiv.subRight b).sum_comp (fun x => f x ^ q)).le)

def restrict (A : Finset G) (f : G → ℝ) (x : G) := if x ∈ A then f x else 0

omit [Fintype G] [AddCommGroup G] in
theorem restrict_nonneg (A : Finset G) (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ restrict A f x := by unfold restrict; split;exact hf _;exact le_rfl

omit [AddCommGroup G] in
theorem restrict_power (hq : 2 ≤ q) (A : Finset G) (f : G → ℝ) :
    powerSum q (restrict A f) = ∑ x ∈ A, f x ^ q := by
  simp [powerSum,restrict,ite_pow,zero_pow (show q ≠ 0 by omega)]

omit [Fintype G] in
theorem restricted_bound (hB : B.Nonempty) (hf : ∀ x ∈ A, f x ≤ a) (z : G) :
    smooth B (restrict A f) z ≤ a / B.card * reprs A B z := by
  rw [smooth,div_mul_eq_mul_div,reprs]
  refine div_le_div_of_nonneg_right ?_ (size_pos hB).le
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_le_sum fun b _ => by
    unfold restrict
    split
    · exact hf _ (by assumption)
    exact le_rfl

theorem smooth_energy (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (ha : 0 ≤ a) (hu : ∀ x ∈ A, f x ≤ a) :
    powerSum q (smooth B (restrict A f)) ≤
      (a/B.card)^q * (B.card:ℝ)^(q-2) * energy A B := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reprs_moment hq A B) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun x _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (smooth_nonneg B (restrict_nonneg A hf) x) (restricted_bound hB hu x) _

/-- Simultaneous size and energy estimates from one dyadic class. The
restriction keeps the actual atom weights. -/
theorem bin_energy (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (ha : 0 < a) (hc : ∀ x ∈ A, a < f x ∧ f x ≤ 2*a) {t : ℝ} (ht : 0 ≤ t)
    (hl : (2:ℝ)^q * t * powerSum q f ≤ powerSum q (smooth B (restrict A f))) :
    t * powerSum q f ≤ a^q * A.card ∧ t * A.card * B.card^2 ≤ energy A B := by
  have hb : 0 < (B.card:ℝ) := size_pos hB
  have hu := smooth_contracts hq hB (restrict_nonneg A hf)
  rw [restrict_power hq] at hu
  have hh : a^q * A.card ≤ powerSum q f := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (g := fun x => f x ^ q) fun x hx =>
      pow_le_pow_left₀ ha.le (hc x hx).1.le _).trans
      (subset_sum_le (subset_univ _) fun x => pow_nonneg (hf x) _)
  constructor
  · have hh' := (hl.trans hu).trans (sum_le_sum (g := fun _ => (2*a)^q)
      fun x hx => pow_le_pow_left₀ (hf x) (hc x hx).2 _)
    rw [sum_const,nsmul_eq_mul,mul_pow] at hh'
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q)
    linarith only [hh']
  have he := smooth_energy hq hB hf (by positivity : 0 ≤ 2*a) (fun x hx => (hc x hx).2)
  have he' : ((2*a)/B.card)^q * (B.card:ℝ)^(q-2) = 2^q * a^q / B.card^2 := by
    rw [div_pow,mul_pow,div_mul_eq_mul_div]
    conv_lhs => rhs;rw [← Nat.sub_add_cancel hq,pow_add]
    field_simp
  rw [he',div_mul_eq_mul_div] at he
  have hfull := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^q*t)).trans
    (hl.trans he)
  rw [le_div_iff₀ (by positivity)] at hfull
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q*a^q)
  linarith only [hfull]

end
end EvenPowerDigits.Dim.Paper
