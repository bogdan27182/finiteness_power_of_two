module

public import CountingV3.FirstGrid

@[expose] public section


/-! The second arc uses the odd frequencies at depth twenty. Both
angular endpoints are used separately at each digit. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1500000

def upper (a b τ x : ℝ) :=
  max ‖symbol (G a) x‖ ‖symbol (G b) x‖ + τ

theorem upper_spec {a b τ t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : (∑ d ∈ range 10, squareCost d) * (5*(b-a)^2) ≤ τ) (x : ℝ) :
    ‖symbol (G (mix t a b)) x‖ ≤ upper a b τ x := by
  refine (angular_chord G_curve a b ht he x).trans (add_le_add_left ?_ τ)
  generalize ‖symbol (G a) x‖ = u
  generalize ‖symbol (G b) x‖ = v
  linarith only [mul_le_mul_of_nonneg_left (le_max_left u v) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (le_max_right u v) ht.1]

def upperProduct (a b τ : ℝ) (s : ℕ) (x : ℝ) :=
  ∏ i ∈ range s, upper a b τ (10^i*x)

theorem upper_product {a b τ t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : (∑ d ∈ range 10, squareCost d) * (5*(b-a)^2) ≤ τ) (s : ℕ) (x : ℝ) :
    ‖poly (G (mix t a b)) s x‖ ≤ upperProduct a b τ s x := by
  induction s with
  | zero => simp [poly,coeff,upperProduct]
  | succ s ih =>
    rw [poly_top,norm_mul,upperProduct,prod_range_succ,mul_comm]
    exact mul_le_mul ih (upper_spec ht he _) (norm_nonneg _) ((norm_nonneg _).trans ih)

def SecondGrid (a b τ β : ℝ) : Prop :=
  (∑ d ∈ range 10, squareCost d) * (5*(b-a)^2) ≤ τ ∧
  upper a b τ 0 / 2 ≤ β^2 ∧
  (∑ n ∈ range (2^19), upperProduct a b τ 20 ((1+2*n)/2^20)) ≤
    2^20 * ((β^2-upper a b τ 0/2)*(β^2)^19)

theorem second_grid {a b τ β t : ℝ} (h : SecondGrid a b τ β) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    FourierTest (g (mix t a b)) β 19 := by
  obtain ⟨he,hb,h⟩ := h
  have hw : total (sq (g (mix t a b))) ≤ upper a b τ 0 := by
    refine le_trans ?_ (upper_spec ht he 0)
    have h₀ := symbol_integer (sq (g (mix t a b))) 0
    rw [Nat.cast_zero] at h₀
    rw [G,h₀,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine ⟨by linarith only [hw,hb],?_⟩
  refine le_trans (sum_le_sum (s := range (2^19)) fun n _ =>
    upper_product ht he 20 ((1+2*n)/2^20)) (h.trans ?_)
  gcongr

end
end CountingV3.Disc
