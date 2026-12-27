import EvenPowerDigits.Phase
import EvenPowerDigits.Harmonic
import EvenPowerDigits.Decay

/-! Complete a linear phase and deduce the class estimate from cancellation
on the decimal words. -/

namespace EvenPowerDigits

open Finset Filter

theorem completion_partial {w : ℕ} (hw : 1 ≤ w) (β : ℝ) {T : ℕ} (hT : T ≤ 5^w)
    (S : Finset ℕ) (t : ℕ → ℕ) (ht : ∀ X, t X < 5^w) (f : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a : ℤ, ‖∑ X ∈ S, chi w (a*t X) * f X‖ ≤ M) :
    ‖∑ X ∈ S, (if t X < T then e (β*t X) else 0) * f X‖ ≤ 81 * w * M := by
  obtain ⟨b,hb⟩ := dirichlet_mass_partial w β hw hT
  let D := fun j : ℕ => dirichlet T (β - ((b+j : ℤ) : ℝ) / 5^w)
  have he (X : ℕ) : (5:ℂ)^w * ((if t X < T then e (β*t X) else 0) * f X) =
      ∑ j ∈ range (5^w), D j * (chi w ((b+j)*t X) * f X) := by
    have hh := invert_partial (ht X) hT β b
    push_cast at hh
    rw [← mul_assoc, hh, sum_mul]
    apply sum_congr rfl
    intro j _
    unfold D chi
    push_cast
    rw [mul_assoc]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5^w by positivity)
  rw [← show ‖(5:ℂ)^w‖ = (5:ℝ)^w by simp, ← norm_mul, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (5^w), ‖D j‖ * M := by
      refine sum_le_sum (fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_assoc]
      simp only [norm_pow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right hb hM

theorem completion {w : ℕ} (hw : 1 ≤ w) (β : ℝ)
    (S : Finset ℕ) (t : ℕ → ℕ) (ht : ∀ X, t X < 5^w) (f : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a : ℤ, ‖∑ X ∈ S, chi w (a*t X) * f X‖ ≤ M) :
    ‖∑ X ∈ S, e (β*t X) * f X‖ ≤ 81 * w * M := by
  simpa only [if_pos (ht _)] using completion_partial hw β le_rfl S t ht f hM h

theorem class_with {g C : ℝ} (hg : 0 ≤ g) (hC : 0 < C) (h : QuadraticWith (6/5) g C)
    (l : ℕ) (hl : 1 ≤ l) (τ : ℤ) (a : ℕ) :
    let w := (l+1)/2
    ∀ v < w, ∀ U : ℤ, ¬ 5 ∣ U → ∀ u : ℝ,
      |∑ m ∈ lowerClass l τ a,
          Real.cos (2 * Real.pi * ((5^v * U : ℤ) : ℝ) * (2^m / 10^topIndex (l+1)) + u)| ≤
        81*C * w * 2.500012^w * (6/5)^v * g^((w-v)/2) := by
  intro w v hv U hU u
  let s := l+1-w
  let q := w-v
  have hw : w = (l+1)/2 := rfl
  have hj : s+w = l+1 := by unfold s; omega
  have htop : topIndex (l+1) = 2*s+w := rfl
  by_cases hne : (lowerClass l τ a).Nonempty
  · obtain ⟨m,H,L,V,hm,hH,hL,hp,he⟩ := Lift.sum_class hl hj hw hne
    obtain ⟨c,β,A,hc,hA,hφ⟩ := Lift.phase (w := w) (by omega) hv hm hH hU hp
    let x := fun n : ℕ => (((5^v * U : ℤ) : ℝ) * ((2:ℝ)^n / 10^topIndex (l+1)))
    refine le_trans (b := ‖∑ n ∈ lowerClass l τ a, e (x n)‖) ?_ ?_
    · simpa only [x,mul_assoc] using cos_sum_le (lowerClass l τ a) x u
    rw [he]
    simp only [x, htop, hφ, ← mul_sum, norm_mul, hc, one_mul]
    let M := C * 2.500012^w * (6/5)^v * g^(q/2)
    have hM : 0 ≤ M := by unfold M; positivity
    have hb (b : ℤ) : ‖∑ X ∈ fiber w V,
        chi w (b * Lift.param w L V X) * chi q (A*(Lift.param w L V X : ℤ)^2)‖ ≤ M := by
      obtain ⟨B,hB⟩ := Lift.completed (show q ≤ w by unfold q; omega) V L A b
      rw [hB]
      have h' := h w q (by unfold q; omega) (by unfold q; omega) V (A*L^2) B
        (Lift.unit_mul hA (Lift.unit_pow hL _))
      rwa [show w-q=v by unfold q; omega] at h'
    refine (completion (w := w) (by omega) β (fiber w V) (Lift.param w L V)
      (Lift.param_lt _ _ _) (fun X => chi q (A*(Lift.param w L V X : ℤ)^2)) hM hb).trans ?_
    unfold M q
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, abs_zero]
    positivity

theorem class_of_quadratic {g : ℝ} (hg : 0 ≤ g) (hq : QuadraticBound g) :
    ClassCancellation g := by
  obtain ⟨C,hC,h⟩ := hq
  refine ⟨81*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with l hl
  exact fun τ a _ => class_with hg hC h l hl τ a

end EvenPowerDigits
