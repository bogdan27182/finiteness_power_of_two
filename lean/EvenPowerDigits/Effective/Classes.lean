import EvenPowerDigits.Effective.Quadratic

namespace EvenPowerDigits.Effective

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {l a : ℕ} {τ : ℤ}

theorem frequency (hl : 50000 ≤ l) (τ : ℤ) (a : ℕ)
    (i : ℕ) (hi : i < height (l+1)) (F : ℤ) (hf : InGroup i F) (u : ℝ) :
    |∑ m ∈ lowerClass l τ a,
          cos (2 * π * F * (2^m / 10^topIndex (l+1)) + u)| ≤
        (lowerClass l τ a).card / (2 * 3.295^(height (l+1))) * 2^i := by
  let w := (l+1)/2
  let h := height (l+1)
  have hw : h = w/100 := rfl
  have hh : 250 ≤ h := by unfold w at hw;omega
  rcases (lowerClass l τ a).eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨v,U,hv,hU,rfl⟩ := hf.split
  have hv' : v ≤ 2*h := by change i < h at hi;omega
  have hc := class_with (by norm_num) (by positivity) short_with l (by omega)
    τ a v (show v < w by omega) U hU u
  refine hc.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
  rw [le_div_iff₀' (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4294967296)
  rw [← mul_assoc]
  exact (scale hh hw hv').trans (class_lower hne)

theorem test (hl : 50000 ≤ l) (τ : ℤ) (a : ℕ) :
    (∑ m ∈ lowerClass l τ a, classTest digitPolynomial height l τ m) ≤
      2 * (lowerClass l τ a).card := by
  let A := lowerClass l τ a
  let r := height (l+1)
  let x := fun m : ℕ => ((2:ℝ)^m - τ) / 10^topIndex (l+1)
  let M := A.card / (2 * (3.295:ℝ)^r)
  have he := Fourier.product_error (A := A) (x := x) (j := 0) (r := r)
    (M := M) (by unfold M; positivity) (by
      rw [zero_add]
      intro i hi F hf u
      apply le_trans _ (frequency hl τ a i hi F hf (u - 2*π*F*((τ:ℝ)/10^topIndex (l+1))))
      apply le_of_eq
      congr 1
      refine sum_congr rfl (fun m _ => ?_)
      unfold x
      congr 1
      ring)
  have he' : Fourier.twist A x 0 r 0 0 = ∑ m ∈ A, classTest digitPolynomial height l τ m := by
    simp [Fourier.twist,classTest,x,r]
  rw [he',pow_zero,mul_one,show 2*3.295^r * M = A.card by
    unfold M;field_simp] at he
  change (∑ m ∈ A, classTest digitPolynomial height l τ m) ≤ 2 * A.card
  linarith only [(abs_le.mp he).2]

theorem per_class (hl : 50000 ≤ l) (τ : ℤ) (a : ℕ) :
    (2.007:ℝ)^(height (l+1)) * (bothClass height l τ a).card ≤
      2 * (lowerClass l τ a).card := by
  refine le_trans (positive_test_bound (both_subset height l τ a)
    (fun m _ => product_nonneg digitPolynomial_nonneg _ _) ?_) (test hl τ a)
  intro m hm
  have hd := (mem_filter.mp (mem_filter.mp hm).1).2
  have hh : 2*height (l+1)+1 ≤ topIndex (l+1) := by unfold height topIndex;omega
  simpa [classTest] using product_on_blocks digitPolynomial_arc height l hh ((2:ℤ)^m - τ) hd

theorem per_period (hl : 50000 ≤ l) (τ : ℤ) :
    (2.007:ℝ)^(height (l+1)) * (tested l (blocks height l) τ).card ≤
      2 * (tested l (range (l+1)) τ).card := by
  rw [sum_classes l (tested l (blocks height l) τ),sum_classes l (tested l (range (l+1)) τ),
    mul_sum,mul_sum]
  exact sum_le_sum fun a _ => per_class hl τ a

end
end EvenPowerDigits.Effective
