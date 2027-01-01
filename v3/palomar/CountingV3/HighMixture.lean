module

public import CountingV3.HighLift

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s r k h : ℕ}

theorem branch_sum {n : ℕ} (f : R5 r → R5 h → ℝ)
    (w : Fin n → ℝ) (g : Fin n → R5 r → R5 h → ℝ) {D W : ℝ} (hd : 0 ≤ D)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≤ W)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ ∑ i, w i * g i a b)
    (h : ∀ i, Expands (g i) D) : Expands f (D*W) := by
  refine Expands.sum _ g w (fun _ => D) _ hw (fun _ => hd) hf ?_ h
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hW hd

/-- A table for the high frequency block bounds every translated
coefficient in a single low residue. -/
def Upper (k h : ℕ) (U : R5 k → ℝ) (D : ℝ) :=
  ∀ d : R5 (k+h), ∃ (n : ℕ) (F : Fin n → R5 h → ℝ) (b : Fin n → ℝ),
    (∀ i, 0 ≤ b i ∧ ∀ z, 0 ≤ F i z) ∧ (∑ i, b i) ≤ U (first k h d) ∧
    (∀ ξ t : R5 (k+h), 2^(k+h)*ξ = 2^(k+h)*d + 10^k*t →
      supFT (k+h) ξ ≤ ∑ i, b i * F i (reduce k h t)) ∧
    ∀ i, ∀ s r, 0 < s → h ≤ r → ∀ (a : R5 s), ¬5 ∣ a.val → ∀ p : ℕ, ¬5 ∣ p →
      ∀ L : R5 (k+h), IsUnit L → ∀ c x y, Expands (innerSum s r k h a p L c (F i) x y) D

theorem inner_nn {F : R5 h → ℝ} (hf : ∀ z, 0 ≤ F z)
    (a : R5 s) (p : ℕ) (L : R5 (k+h)) (c : ℤ) (x y : ℝ) (u : R5 r) (b : R5 h) :
    0 ≤ innerSum s r k h a p L c F x y u b :=
  sum_nonneg fun _ _ => mul_nonneg (pos ..) (mul_nonneg (hf _) (pos ..))

theorem reorder {α : Type} (S : Finset α) {l m n : ℕ} (w : Fin l → ℝ) (z : Fin m → ℝ)
    (q : Fin n → ℝ) (A : Fin l → α → ℝ) (B : Fin m → α → ℝ) (C : Fin n → α → ℝ) :
    (∑ v ∈ S, (∑ i, w i * A i v) * ((∑ t, q t * C t v) * ∑ j, z j * B j v)) =
    ∑ i, w i * ∑ j, z j * ∑ t, q t * ∑ v ∈ S, A i v * (C t v * B j v) := by
  simp only [mul_sum]
  conv_rhs =>
    enter [2,i,2,j]
    rw [sum_comm]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin l)))]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  ring

end
end CountingV3.Projected
