module

public import CountingV3.Pointwise
public import CountingV3.Valuation
public import CountingV3.Reduction

@[expose] public section


/-! Section 6. The uniform estimate applies to one prescribed parity
pattern at a time. Counting the fibers also bounds the number of
different patterns that occur. -/
namespace CountingV3
noncomputable section
open Real Finset Filter
open scoped Classical
set_option maxHeartbeats 1300000

def PerPattern : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ⊆ range (2*t 3.82255 X), ∀ a m : ℕ, ∀ b : ℤ,
      1 ≤ a → ¬ 5 ∣ a → ¬ 5 ∣ m →
      ((hits (2*t 3.82255 X) X a m b T).card : ℝ) ≤ A * X ^ (0.504512581:ℝ)

theorem per_pattern (ht : Transfer 3.82255) (hs : UniformSum) : PerPattern := by
  obtain ⟨A,hA,h⟩ := ht
  obtain ⟨D,hD,g⟩ := hs
  refine ⟨A*(5+D),by positivity,?_⟩
  filter_upwards [h,g,eventually_ge_atTop (1:ℝ)] with X hh hg hx
  obtain ⟨perm,hperm⟩ := hh
  intro T hT a m b ha ha' hm
  let u := (unit_nat (t 3.82255 X) ha').unit
  exact (hperm T hT u a m b ha ha' hm rfl).trans
    (combine (by norm_num) (by norm_num) (by norm_num) exponent_individual hx hA hD
      (hg T hT (perm u)))

def patterns (s : ℕ) (X : ℝ) :=
  (Icc 1 ⌊X⌋₊).image fun j => mask s (2^j)

theorem cover_by_patterns (s : ℕ) (X : ℝ) :
    ⌊X⌋₊ ≤ ∑ T ∈ patterns s X, (hits s X 1 1 0 T).card := by
  have hh : Icc 1 ⌊X⌋₊ ⊆ (patterns s X).biUnion (hits s X 1 1 0) := by
    intro j hj
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hj,mem_filter.mpr ⟨hj,?_,?_⟩⟩
    · simpa using (mem_Icc.mp hj).1
    · simp
  simpa using (card_le_card hh).trans (card_biUnion_le ..)

theorem diversity (h : PerPattern) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      B * X ^ (0.495487:ℝ) ≤ (patterns (2*t 3.82255 X) X).card := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨1/(2*A),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with X hp hx
  have hx' : 0 < X := by linarith
  let s := 2*t 3.82255 X
  have he (T) (hT : T ∈ patterns s X) :
      ((hits s X 1 1 0 T).card:ℝ) ≤ A * X^(0.504513:ℝ) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hT
    exact (hp _ (filter_subset _ _) 1 1 0 le_rfl (by decide) (by decide)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hA.le)
  have hh : X/2 ≤ (patterns s X).card * (A * X^(0.504513:ℝ)) := by
    calc
      _ ≤ (⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,hx]
      _ ≤ ∑ T ∈ patterns s X, ((hits s X 1 1 0 T).card:ℝ) := by
        exact_mod_cast cover_by_patterns s X
      _ ≤ _ := by simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < A * X^(0.504513:ℝ))
  refine le_trans (le_of_eq ?_) hh
  rw [mul_mul_mul_comm,← Real.rpow_add hx',show (0.495487:ℝ)+0.504513=1 by norm_num,rpow_one]
  field_simp

end
end CountingV3
