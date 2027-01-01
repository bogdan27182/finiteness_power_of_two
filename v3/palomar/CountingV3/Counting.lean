module

public import CountingV3.Scales
public import CountingV3.Digits
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! The strict gap in the individual estimate absorbs the cost of the masks. -/
namespace CountingV3
noncomputable section
open Real Filter Finset

def PatternBound : Prop := ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ⊆ range (2*t 3.82255 X),
      ((hits (2*t 3.82255 X) X 1 1 0 T).card : ℝ) ≤ A * X ^ (0.504512581:ℝ)

theorem log_loss {p e : ℝ} (hp : 3 ≤ p) (he : 0 < e) (K : ℕ) : ∀ᶠ X : ℝ in atTop,
    (((2*t p X:ℕ):ℝ)+1)^K ≤ 2^K * X ^ e := by
  have hh := (isLittleO_log_rpow_rpow_atTop K
    he).bound one_pos
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with X h hx hl
  have hx' : 0 < X := by linarith
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at h
  have hL := length_le hp hx
  have hb := block_le hp X
  have ht : ((2*t p X:ℕ):ℝ)+1 ≤ 2 * log X := by
    push_cast
    have hn := Nat.cast_nonneg (α := ℝ) (L p X)
    have h₀ : 2*p ≤ (2*p-1)*log 5 := by nlinarith only [hp,log5000000.1]
    linarith only [hL,hb,hl,mul_le_mul_of_nonneg_left h₀ hn]
  exact (pow_le_pow_left₀ (by positivity) ht K).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (by positivity))

theorem counting_of_patterns (h : PatternBound) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → (S K X : ℝ) ≤ C * X^(0.504513:ℝ) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.and (log_loss (p := 3.82255) (e := 0.504513 - 0.504512581)
    (by norm_num) (by norm_num) K))
  refine ⟨max (2^K*A) M,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro X hx
  have hx' : 0 < X := by linarith
  rcases le_total M X with hmx|hxm
  · obtain ⟨ha,hb⟩ := hM X hmx
    calc
      _ ≤ _ := mask_union K (2*t 3.82255 X) X _ (by positivity) ha
      _ ≤ 2^K * X^(0.504513-0.504512581:ℝ) * (A * X^(0.504512581:ℝ)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 2^K*A * X^(0.504513:ℝ) := by rw [Real.rpow_sub hx']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hc : S K X ≤ ⌊X⌋₊ := by
    unfold S
    exact (card_filter_le _ _).trans (by simp)
  have hX : (S K X:ℝ) ≤ X :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le hx'.le)
  exact (hX.trans hxm).trans ((le_max_right (2^K*A) M).trans
    (le_mul_of_one_le_right (by linarith [le_max_right (2^K*A) M])
      (Real.one_le_rpow (by linarith) (by norm_num))))

end
end CountingV3
